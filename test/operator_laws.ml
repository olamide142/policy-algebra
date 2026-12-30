(* Laws of the Phase 5a operators (docs/algebra-laws.md, sections IF, PR,
   PT, G, AR). Property tests are evidence, not proof. *)

open Policy_algebra
open Fixtures
open Properties
open Law_properties
module G = QCheck.Gen

let test = QCheck.Test.make ~count:300

(* ---------- Arithmetic against an independent overflow reference ---------- *)

let ref_add x y =
  if
    (Int64.compare y 0L > 0 && Int64.compare x (Int64.sub Int64.max_int y) > 0)
    || Int64.compare y 0L < 0
       && Int64.compare x (Int64.sub Int64.min_int y) < 0
  then None
  else Some (Int64.add x y)

let ref_sub x y =
  if
    (Int64.compare y 0L < 0 && Int64.compare x (Int64.add Int64.max_int y) > 0)
    || Int64.compare y 0L > 0
       && Int64.compare x (Int64.add Int64.min_int y) < 0
  then None
  else Some (Int64.sub x y)

let edge =
  G.oneof_weighted
    [
      (4, value);
      ( 2,
        G.oneof_list
          [
            Int64.max_int;
            Int64.min_int;
            Int64.pred Int64.max_int;
            Int64.succ Int64.min_int;
            1L;
            -1L;
          ] );
      (2, G.map Int64.of_int G.int);
    ]

let arb_pair =
  QCheck.make
    ~print:(fun (x, y) -> Printf.sprintf "x = %Ld, y = %Ld" x y)
    G.(pair edge edge)

let eval_on x y e =
  match Expr.eval snap0 ~id:"t" (item ~a:x ~b:y "t") e with
  | Ok v -> Some v
  | Error (Error.Overflow _) -> None
  | Error e -> QCheck.Test.fail_reportf "unexpected %s" (Error.to_string e)

let arith_laws =
  [
    test ~name:"AR1 add is exact or reports overflow" arb_pair (fun (x, y) ->
        eval_on x y Expr.(add a b) = ref_add x y);
    test ~name:"AR2 sub is exact or reports overflow" arb_pair (fun (x, y) ->
        eval_on x y Expr.(sub a b) = ref_sub x y);
    test ~name:"AR3 min and max never overflow" arb_pair (fun (x, y) ->
        eval_on x y Expr.(min_ a b)
        = Some (if Int64.compare x y <= 0 then x else y)
        && eval_on x y Expr.(max_ a b)
           = Some (if Int64.compare x y >= 0 then x else y));
  ]

(* ---------- Conditional ---------- *)

let arb_if =
  QCheck.make
    ~print:(fun (items, p, q, n) ->
      Printf.sprintf "%s\np: %s\nq: %s\nthreshold: %Ld" (show_items items)
        (show_ppred p) (show_ppred q) n)
    G.(quad gen_partial_items gen_ppred gen_ppred value)

let if_laws =
  [
    test ~name:"IF1 if_ true_ p q = p, errors included" arb_if
      (fun (items, p, q, _) ->
        let p = Policy.filter (ppred_expr p)
        and q = Policy.filter (ppred_expr q) in
        filter_ids Policy.(if_ Expr.true_ p q) items = filter_ids p items);
    test ~name:"IF2 if_ false_ p q = q, errors included" arb_if
      (fun (items, p, q, _) ->
        let p = Policy.filter (ppred_expr p)
        and q = Policy.filter (ppred_expr q) in
        filter_ids Policy.(if_ Expr.false_ p q) items = filter_ids q items);
    test ~name:"IF3 if_ c p p = p for a total condition" arb_if
      (fun (items, p, _, n) ->
        let p = Policy.filter (ppred_expr p) in
        filter_ids Policy.(if_ Expr.(ge cap (ctx_int n)) p p) items
        = filter_ids p items);
    test ~name:"IF4 if_ follows its condition" arb_if (fun (items, p, q, n) ->
        let p = Policy.filter (ppred_expr p)
        and q = Policy.filter (ppred_expr q) in
        let chosen = if Int64.compare 5L n >= 0 then p else q in
        filter_ids Policy.(if_ Expr.(ge cap (ctx_int n)) p q) items
        = filter_ids chosen items);
    test ~name:"IF5 simplify folds constant conditions, errors included" arb_if
      (fun (items, p, q, _) ->
        let p = Policy.filter (ppred_expr p)
        and q = Policy.filter (ppred_expr q) in
        let original = Policy.(if_ Expr.true_ (p >>> id) q) in
        filter_ids (Rewrite.fold_conditions original) items
        = filter_ids original items);
  ]

(* ---------- Product, partition, guard ---------- *)

let pair_ids p items =
  Result.map
    (fun (x, y) -> (Candidate_set.ids x, Candidate_set.ids y))
    (Eval.check_and_run p snap0 (set_exn items))

let product_laws =
  [
    test ~name:"PR1 both p q >> fst_ = p when q is total" arb_if
      (fun (items, p, q, _) ->
        let total_q = match q with Total _ -> true | _ -> false in
        QCheck.assume total_q;
        let p = Policy.filter (ppred_expr p)
        and q = Policy.filter (ppred_expr q) in
        filter_ids Policy.(both p q >>> fst_) items = filter_ids p items);
    test ~name:"PR2 both p q >> snd_ = q when p is total" arb_if
      (fun (items, p, q, _) ->
        let total_p = match p with Total _ -> true | _ -> false in
        QCheck.assume total_p;
        let p = Policy.filter (ppred_expr p)
        and q = Policy.filter (ppred_expr q) in
        filter_ids Policy.(both p q >>> snd_) items = filter_ids q items);
    test
      ~name:
        "PT1 partition = (filter p, filter (not p)); same first error as \
         filter p"
      arb_if (fun (items, p, _, _) ->
        let pe = ppred_expr p in
        match
          ( pair_ids (Policy.partition pe) items,
            filter_ids (Policy.filter pe) items )
        with
        | Ok (acc, rej), Ok (kept, _) ->
            acc = kept
            && rej
               = List.filter (fun id -> not (List.mem id kept)) (ids_of items)
        | Error e1, Error e2 -> e1 = e2
        | _ -> false);
    test
      ~name:
        "G1 guard never changes the selection and lists exactly the violators"
      arb_take (fun (items, keys, k) ->
        let pred = Expr.(ge a (int 0L)) in
        let sel = run Policy.(rank_policy keys >>> take k) items in
        match run Policy.(rank_policy keys >>> take k >>> guard pred) items with
        | Verdict.Accepted s ->
            Selection.ids s = Selection.ids sel
            && List.for_all
                 (fun (e : _ Candidate_set.entry) ->
                   Int64.compare e.value.a 0L >= 0)
                 (Selection.entries sel)
        | Rejected { violations; _ } ->
            violations
            = List.filter_map
                (fun (e : _ Candidate_set.entry) ->
                  if Int64.compare e.value.a 0L < 0 then Some e.id else None)
                (Selection.entries sel)
            && violations <> []);
  ]

(* ---------- Rewrites over nested pipelines ---------- *)

let arb_nested =
  QCheck.make
    ~print:(fun (items, (p, q), (keys, n)) ->
      Printf.sprintf "%s\np: %s\nq: %s\nkeys: %s\nthreshold: %Ld"
        (show_items items) (show_ppred p) (show_ppred q) (show_keys keys) n)
    G.(
      triple gen_partial_items (pair gen_ppred gen_ppred) (pair gen_keys value))

let nested_laws =
  [
    test ~name:"S3 simplify preserves decision and success inside if_ and both"
      arb_nested (fun (items, (p, q), (keys, n)) ->
        let pick r =
          Policy.(
            filter (ppred_expr p)
            >>> id
            >>> filter (ppred_expr q)
            >>> rank (policy_keys r)
            >>> take 1)
        in
        let policy =
          Policy.(
            if_
              Expr.(ge cap (ctx_int n))
              (pick keys)
              (both (pick keys) (pick []) >>> snd_))
        in
        same_success
          (decide
             (Rewrite.simplify ~preserve:Decision_and_success policy)
             sel_out items)
          (decide policy sel_out items));
  ]

(* The filter trace lists every input candidate with whether it was kept.
   Its definition is the membership test below; the evaluator computes it by
   a linear merge, which this property pins to the definition. *)
let trace_laws =
  [
    test ~name:"T1 filter trace marks exactly the kept candidates"
      (QCheck.make G.(pair gen_partial_items gen_ppred))
      (fun (items, p) ->
        let set = set_exn items in
        match Check.policy (Policy.filter (ppred_expr p)) with
        | Error _ -> false
        | Ok c -> (
            match Eval.run_traced c snap0 set with
            | Ok (out, [ Eval.Filtered { decisions; _ } ]) ->
                let kept = Candidate_set.ids out in
                decisions
                = List.map
                    (fun id -> (id, List.mem id kept))
                    (Candidate_set.ids set)
            | Ok _ -> false
            | Error _ -> true));
  ]

let all = arith_laws @ if_laws @ product_laws @ nested_laws @ trace_laws
