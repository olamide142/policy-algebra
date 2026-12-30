(* Algebra laws (docs/algebra-laws.md) as property tests: README section
   12.2 properties 5, 6 and 14, plus the laws behind each Rewrite function.
   An empirical property is evidence, not proof; the proof sketches are in
   the doc. *)

open Policy_algebra
open Fixtures
open Properties
module G = QCheck.Gen

(* Partial predicates read [maybe] (missing for ids "missing...") and
   [maybe_b] (missing for ids "nob..."), so evaluation can fail. *)
let gen_partial_items =
  G.(
    int_range 0 15 >>= fun n ->
    flatten_list
      (List.init n (fun i ->
           map3
             (fun prefix (a, b) cost ->
               { id = Printf.sprintf "%s%02d" prefix i; a; b; cost })
             (oneof_weighted
                [ (6, return "c"); (1, return "missing"); (1, return "nob") ])
             (pair value value) nonneg_cost)))

type ppred =
  | Total of pred
  | Uses_maybe of Expr.cmp * int64
  | Uses_maybe_b of Expr.cmp * int64

let gen_ppred =
  G.(
    oneof_weighted
      [
        (3, map (fun p -> Total p) gen_pred);
        ( 1,
          map2
            (fun op n -> Uses_maybe (op, n))
            (oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ])
            value );
        ( 1,
          map2
            (fun op n -> Uses_maybe_b (op, n))
            (oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ])
            value );
      ])

let ppred_expr = function
  | Total p -> pred_expr p
  | Uses_maybe (op, n) -> Expr.cmp op maybe (Expr.int n)
  | Uses_maybe_b (op, n) -> Expr.cmp op maybe_b (Expr.int n)

(* ---------- Typed random pipelines (property 14) ---------- *)

type tail =
  | T_none
  | T_rank of key list
  | T_take of key list * int
  | T_best of key list
  | T_pack of key list * int64

type plan = { filters : ppred list; tail : tail; ids_at : bool list }

let gen_tail =
  G.(
    oneof
      [
        return T_none;
        map (fun k -> T_rank k) gen_keys;
        map2 (fun k n -> T_take (k, n)) gen_keys (int_range 0 5);
        map (fun k -> T_best k) gen_keys;
        map2 (fun k b -> T_pack (k, b)) gen_keys gen_budget;
      ])

let gen_plan total =
  G.(
    map3
      (fun filters tail ids_at -> { filters; tail; ids_at })
      (list_size (int_range 0 4)
         (if total then map (fun p -> Total p) gen_pred else gen_ppred))
      gen_tail
      (list_size (int_range 0 6) bool))

let show_ppred p = Expr.to_string (ppred_expr p)

let show_tail = function
  | T_none -> "none"
  | T_rank k -> "rank " ^ show_keys k
  | T_take (k, n) -> Printf.sprintf "rank %s >> take %d" (show_keys k) n
  | T_best k -> "best " ^ show_keys k
  | T_pack (k, b) -> Printf.sprintf "rank %s >> pack %Ld" (show_keys k) b

let show_plan p =
  Printf.sprintf "filters: [%s]; tail: %s"
    (String.concat "; " (List.map show_ppred p.filters))
    (show_tail p.tail)

type outcome = (string list * int64 option, Error.t list) result

let decide (type b) (p : (snap, item Candidate_set.t, b) Policy.t)
    (render : b -> string list * int64 option) items : outcome =
  Result.map render (Eval.check_and_run p snap0 (set_exn items))

let set_out s = (Candidate_set.ids s, None)
let alloc_out a = (Allocation.ids a, Some (Allocation.used a))
let rank_out r = (Ranked.ids r, None)
let sel_out s = (Selection.ids s, None)

type shape = Left | Right | With_ids

(* Build the same pipeline with different bracketing / extra identities,
   then run it, optionally after a rewrite. *)
let build_and_run ?(rewrite = true) ?(preserve = Rewrite.Decision_and_success)
    ~shape ~simplify plan items =
  let ids = ref plan.ids_at in
  let maybe_id p =
    match (shape, !ids) with
    | With_ids, true :: rest ->
        ids := rest;
        Policy.(id >>> p >>> id)
    | With_ids, false :: rest ->
        ids := rest;
        p
    | _ -> p
  in
  let fs =
    List.map (fun p -> maybe_id (Policy.filter (ppred_expr p))) plan.filters
  in
  let pre =
    match shape with
    | Left -> List.fold_left Policy.( >>> ) Policy.id fs
    | Right | With_ids -> List.fold_right Policy.( >>> ) fs Policy.id
  in
  let finish (type b) (tl : (snap, item Candidate_set.t, b) Policy.t) render =
    let p =
      match shape with
      | Left -> Policy.(pre >>> tl)
      | Right | With_ids -> Policy.(pre >>> maybe_id tl)
    in
    let p = if rewrite && simplify then Rewrite.simplify ~preserve p else p in
    decide p render items
  in
  let rk k = Policy.rank (policy_keys k) in
  match plan.tail with
  | T_none -> finish Policy.id set_out
  | T_rank k -> finish (rk k) rank_out
  | T_take (k, n) -> (
      match shape with
      | Left -> finish Policy.(rk k >>> take n) sel_out
      | _ -> finish Policy.(rk k >>> maybe_id (take n)) sel_out)
  | T_best k -> finish (Policy.best (policy_keys k)) sel_out
  | T_pack (k, b) ->
      finish
        Policy.(rk k >>> greedy_pack ~cost ~budget:(Expr.ctx_int b))
        alloc_out

let arb_plan total =
  QCheck.make
    ~print:(fun (items, plan) -> show_items items ^ "\n" ^ show_plan plan)
    G.(pair (if total then gen_items else gen_partial_items) (gen_plan total))

let same_success (a : outcome) (b : outcome) =
  match (a, b) with
  | Ok x, Ok y -> x = y
  | Error _, Error _ -> true
  | _ -> false

let test = QCheck.Test.make ~count:300

let pipeline_laws =
  [
    test
      ~name:
        "14a associativity: left and right bracketing agree, errors included"
      (arb_plan false) (fun (items, plan) ->
        build_and_run ~shape:Left ~simplify:false plan items
        = build_and_run ~shape:Right ~simplify:false plan items);
    test
      ~name:
        "14b identity: inserting id anywhere changes nothing, errors included"
      (arb_plan false) (fun (items, plan) ->
        build_and_run ~shape:With_ids ~simplify:false plan items
        = build_and_run ~shape:Right ~simplify:false plan items);
    test ~name:"S1 simplify preserves decisions of total pipelines"
      (arb_plan true) (fun (items, plan) ->
        build_and_run ~shape:With_ids ~simplify:true plan items
        = build_and_run ~shape:Right ~simplify:false plan items);
    test ~name:"S2 simplify preserves decision and success of partial pipelines"
      (arb_plan false) (fun (items, plan) ->
        same_success
          (build_and_run ~shape:With_ids ~simplify:true plan items)
          (build_and_run ~shape:Right ~simplify:false plan items));
    test
      ~name:"S4 simplify ~preserve:Exact preserves errors of partial pipelines"
      (arb_plan false) (fun (items, plan) ->
        build_and_run ~preserve:Exact ~shape:With_ids ~simplify:true plan items
        = build_and_run ~shape:Right ~simplify:false plan items);
  ]

(* ---------- Filter and rank laws ---------- *)

let arb_two_total =
  QCheck.make
    ~print:(fun (items, p, q) ->
      Printf.sprintf "%s\np: %s\nq: %s" (show_items items) (show_pred p)
        (show_pred q))
    G.(triple gen_items gen_pred gen_pred)

let arb_two_partial =
  QCheck.make
    ~print:(fun (items, p, q) ->
      Printf.sprintf "%s\np: %s\nq: %s" (show_items items) (show_ppred p)
        (show_ppred q))
    G.(triple gen_partial_items gen_ppred gen_ppred)

let filter_ids p items = decide p set_out items

let filter_laws =
  [
    test ~name:"F1 filter(true) = id" arb_items (fun items ->
        filter_ids (Policy.filter Expr.true_) items = filter_ids Policy.id items);
    test ~name:"F2 filter(false) is empty" arb_items (fun items ->
        filter_ids (Policy.filter Expr.false_) items = Ok ([], None));
    test ~name:"5 filter commutation (total predicates)" arb_two_total
      (fun (items, p, q) ->
        let p = pred_expr p and q = pred_expr q in
        filter_ids Policy.(filter p >>> filter q) items
        = filter_ids Policy.(filter q >>> filter p) items);
    test ~name:"6 filter fusion (total predicates)" arb_two_total
      (fun (items, p, q) ->
        let p = pred_expr p and q = pred_expr q in
        filter_ids Policy.(filter p >>> filter q) items
        = filter_ids (Policy.filter (Expr.and_ p q)) items);
    test
      ~name:
        "F3 filter fusion preserves decision and success (partial predicates)"
      arb_two_partial (fun (items, p, q) ->
        let p = ppred_expr p and q = ppred_expr q in
        same_success
          (filter_ids Policy.(filter p >>> filter q) items)
          (filter_ids (Policy.filter (Expr.and_ p q)) items));
    test ~name:"F4 filter idempotence (partial predicates, errors included)"
      arb_two_partial (fun (items, p, _) ->
        let p = ppred_expr p in
        filter_ids Policy.(filter p >>> filter p) items
        = filter_ids (Policy.filter p) items);
  ]

let arb_partial_keys =
  QCheck.make
    ~print:(fun (items, keys, with_maybe) ->
      Printf.sprintf "%s\nkeys: %s%s" (show_items items) (show_keys keys)
        (if with_maybe then ", maybe asc" else ""))
    G.(triple gen_partial_items gen_keys bool)

let rank_laws =
  [
    test ~name:"R1 rank >> take 1 = best, errors included" arb_partial_keys
      (fun (items, keys, with_maybe) ->
        let keys =
          policy_keys keys @ if with_maybe then [ Policy.asc maybe ] else []
        in
        decide Policy.(rank keys >>> take 1) sel_out items
        = decide (Policy.best keys) sel_out items);
  ]

(* ---------- Feasibility composition (docs/feasibility.md) ---------- *)

let arb_split =
  QCheck.make
    ~print:(fun (items, (keys, budget, share)) ->
      Printf.sprintf "%s\nkeys: %s\nbudget = %Ld, first share = %d%%"
        (show_items items) (show_keys keys) budget share)
    G.(pair gen_items (triple gen_keys gen_budget (int_range 0 100)))

let feasibility_laws =
  [
    test ~name:"B1 disjoint budget shares compose: total use <= total budget"
      arb_split (fun (items, (keys, budget, share)) ->
        let share = Int64.of_int share in
        let b1 =
          if Int64.compare budget 1_000_000L <= 0 then
            Int64.div (Int64.mul budget share) 100L
          else Int64.mul (Int64.div budget 100L) share
        in
        let b2 = Int64.sub budget b1 in
        let half i = List.filteri (fun j _ -> j mod 2 = i) items in
        let pack b part =
          run
            Policy.(
              rank_policy keys >>> greedy_pack ~cost ~budget:(Expr.ctx_int b))
            part
        in
        let a1 = pack b1 (half 0) and a2 = pack b2 (half 1) in
        match Value.checked_add (Allocation.used a1) (Allocation.used a2) with
        | Some total -> Int64.compare total budget <= 0
        | None -> false);
  ]

let all = pipeline_laws @ filter_laws @ rank_laws @ feasibility_laws
