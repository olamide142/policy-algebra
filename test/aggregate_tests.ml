(* Aggregates and aggregate guards (ADR 0010).
   - AG1: count, sum, min and max over a set agree with list references,
     including the first error (in set order) for partial expressions;
   - AG2: [filter p >>> count Of_set] counts the candidates satisfying p;
   - AG3: [require Of_selection Count Ge k] after [take k] accepts iff the
     ranking had at least k candidates, and never changes the selection;
   - QU1: quorum accepts iff at least k replicas are available, choosing the
     k lowest-latency ones. *)

open Policy_algebra
open Fixtures
module Q = Policy_algebra_examples.Quorum
module G = QCheck.Gen

let test = QCheck.Test.make ~count:300
let run p items = Eval.check_and_run p snap0 (set_exn items)

(* References over (id, value option) lists; None is a missing feature. *)
let first_missing vals =
  List.find_map (fun (id, v) -> if v = None then Some id else None) vals

(* [`Missing id] is the first missing value, [`Overflow id] the candidate
   whose term made a sum overflow. Values are read left to right, so a
   missing value before an overflow is reported first. The sum's overflow
   test is the independent bound check of AR1. *)
let ref_agg kind ~if_empty vals =
  let add_checked acc v =
    if
      (v > 0L && acc > Int64.sub Int64.max_int v)
      || (v < 0L && acc < Int64.sub Int64.min_int v)
    then None
    else Some (Int64.add acc v)
  in
  let rec go acc = function
    | [] -> Ok acc
    | (id, None) :: _ -> Error (`Missing id)
    | (id, Some v) :: rest -> (
        match (kind, acc) with
        | `Sum, Some s -> (
            match add_checked s v with
            | Some s -> go (Some s) rest
            | None -> Error (`Overflow id))
        | `Min, Some m -> go (Some (min m v)) rest
        | `Max, Some m -> go (Some (max m v)) rest
        | (`Min | `Max), None -> go (Some v) rest
        | `Sum, None -> go (Some v) rest)
  in
  match go (match kind with `Sum -> Some 0L | _ -> None) vals with
  | Ok (Some v) -> Ok v
  | Ok None -> Ok if_empty
  | Error e -> Error e

let values items =
  List.map
    (fun (it : item) ->
      ( it.id,
        if String.starts_with ~prefix:"missing" it.id then None else Some it.a
      ))
    items

let error_of = function
  | Error [ Error.Missing_feature { candidate = Some c; _ } ] ->
      Some (`Missing c)
  | Error [ Error.Overflow { candidate = Some c; _ } ] -> Some (`Overflow c)
  | _ -> None

let ag1 =
  test ~name:"AG1 aggregates agree with list references, errors included"
    (QCheck.make ~print:Properties.show_items Law_properties.gen_partial_items)
    (fun items ->
      let vals = values items in
      let check kind ?(if_empty = 0L) p =
        let got = run p items in
        match (ref_agg kind ~if_empty vals, got) with
        | Ok v, Ok w -> v = w
        | Error e, (Error _ as got) -> error_of got = Some e
        | _ -> false
      in
      (* Count reads no feature, so it never fails. *)
      run (Policy.count Of_set) items = Ok (Int64.of_int (List.length items))
      && check `Sum (Policy.sum Of_set maybe)
      && check `Min ~if_empty:99L
           (Policy.min_of Of_set maybe ~if_empty:(Expr.int 99L))
      && check `Max ~if_empty:(-99L)
           (Policy.max_of Of_set maybe ~if_empty:(Expr.int (-99L))))

let ag2 =
  test ~name:"AG2 filter then count counts the satisfying candidates"
    (QCheck.make G.(pair Properties.gen_items (int_range (-5) 5)))
    (fun (items, k) ->
      let k = Int64.of_int k in
      run Policy.(filter Expr.(ge a (int k)) >>> count Of_set) items
      = Ok
          (Int64.of_int
             (List.length (List.filter (fun (it : item) -> it.a >= k) items))))

let ag3 =
  test ~name:"AG3 require count >= k after take k"
    (QCheck.make G.(pair Properties.gen_items (int_range 0 6)))
    (fun (items, k) ->
      let top = Policy.(rank [ asc a ] >>> take k) in
      let guarded =
        Policy.(
          top >>> require Of_selection Count Ge (Expr.int (Int64.of_int k)))
      in
      match (run top items, run guarded items) with
      | Ok sel, Ok (Verdict.Accepted sel') ->
          List.length items >= k && Selection.ids sel = Selection.ids sel'
      | Ok _, Ok (Verdict.Rejected { violations = []; _ }) ->
          List.length items < k
      | _ -> false)

let qu1 =
  test ~name:"QU1 quorum accepts iff k are available, choosing the fastest"
    (QCheck.make
       G.(
         pair (int_range 1 4)
           (list_size (int_range 0 8) (pair bool (int_range 0 50)))))
    (fun (k, rs) ->
      let rs =
        List.mapi
          (fun i (up, l) -> (Printf.sprintf "r%d" i, up, Int64.of_int l))
          rs
      in
      let up =
        List.filter (fun (_, u, _) -> u) rs
        |> List.stable_sort (fun (n1, _, l1) (n2, _, l2) ->
            match compare l1 l2 with 0 -> compare n1 n2 | c -> c)
        |> List.map (fun (n, _, _) -> n)
      in
      match Eval.check_and_run (Q.policy k) () (Q.replicas rs) with
      | Ok (Verdict.Accepted sel) ->
          List.length up >= k
          && Selection.ids sel = List.filteri (fun i _ -> i < k) up
      | Ok (Verdict.Rejected _) -> List.length up < k
      | Error _ -> false)

let unit_tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "sum overflow names the candidate" (fun () ->
        match
          run (Policy.sum Of_set a)
            [ item ~a:Int64.max_int "x"; item ~a:1L "y" ]
        with
        | Error [ Error.Overflow { candidate = Some "y"; expr } ] ->
            Alcotest.(check string) "expr" "sum(set, a)" expr
        | _ -> Alcotest.fail "expected Overflow at y");
    t "min of empty uses the default" (fun () ->
        Alcotest.(check bool)
          "default" true
          (run (Policy.min_of Of_set cost ~if_empty:cap) [] = Ok 5L));
    t "aggregate default unit is checked" (fun () ->
        (* [a] is unitless; [cap] is in resource units. *)
        match Check.policy (Policy.min_of Of_set a ~if_empty:cap) with
        | Error [ Error.Unit_mismatch _ ] -> ()
        | _ -> Alcotest.fail "expected Unit_mismatch (unitless vs resource)");
    t "require threshold unit is checked" (fun () ->
        match
          Check.policy
            Policy.(
              rank [ asc a ] >>> take 2 >>> require Of_selection (Sum a) Ge cap)
        with
        | Error [ Error.Unit_mismatch _ ] -> ()
        | _ -> Alcotest.fail "expected Unit_mismatch");
    t "aggregate over an allocation counts packed candidates" (fun () ->
        let p =
          Policy.(
            rank [ asc a ]
            >>> greedy_pack ~cost ~budget:(Expr.int 5L)
            >>> count Of_allocation)
        in
        Alcotest.(check bool)
          "two packed" true
          (run p
             [
               item ~a:1L ~cost:2L "x";
               item ~a:2L ~cost:3L "y";
               item ~a:3L ~cost:1L "z";
             ]
          = Ok 2L));
  ]

let properties = List.map QCheck_alcotest.to_alcotest [ ag1; ag2; ag3; qu1 ]
