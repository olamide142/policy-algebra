(* Transformations that look plausible but are not equivalences
   (README section 8.3; property 17). Each test asserts that the two sides
   DIFFER on a concrete witness. *)

open Policy_algebra
open Fixtures
module I = Policy_algebra_examples.Inference_requests

let section_10 () = Result.get_ok (I.candidates I.fixture)

let ok_exn = function
  | Ok v -> v
  | Error errs ->
      Alcotest.failf "unexpected: %s"
        (String.concat "; " (List.map Error.to_string errs))

(* C1: guarding after selection is not filtering before selection. *)
let test_select_then_guard () =
  let fits = Expr.(le (field I.memory) (ctx (ctx_field I.memory_available))) in
  let top =
    Named.highest_priority ~priority:(Expr.field I.priority)
      ~sequence:(Expr.field I.enqueue_seq)
  in
  let set = section_10 () in
  let selected = ok_exn (Eval.check_and_run top I.snapshot set) in
  let guarded =
    List.filter
      (fun (e : _ Candidate_set.entry) ->
        Expr.eval I.snapshot ~id:e.id e.value fits = Ok true)
      (Selection.entries selected)
  in
  let filtered_first =
    ok_exn (Eval.check_and_run Policy.(filter fits >>> top) I.snapshot set)
  in
  Alcotest.check ids "select A, then guard rejects it" []
    (List.map (fun (e : _ Candidate_set.entry) -> e.id) guarded);
  Alcotest.check ids "filter first finds C" [ "C" ]
    (Selection.ids filtered_first)

(* C2: independent allocations from one shared budget can jointly exceed
   it; disjoint shares cannot (law B1). *)
let test_shared_budget () =
  let pack budget items =
    run_exn
      Policy.(
        rank [ asc a ] >>> greedy_pack ~cost ~budget:(Expr.ctx_int budget))
      snap0 items
  in
  let left = [ item ~a:1L ~cost:4L "x" ]
  and right = [ item ~a:1L ~cost:4L "y" ] in
  let shared =
    Int64.add (Allocation.used (pack 5L left)) (Allocation.used (pack 5L right))
  in
  Alcotest.(check bool)
    "both use the full budget: 8 > 5" true
    (Int64.compare shared 5L > 0);
  let split =
    Int64.add (Allocation.used (pack 2L left)) (Allocation.used (pack 3L right))
  in
  Alcotest.(check bool)
    "disjoint shares 2 + 3: within 5" true
    (Int64.compare split 5L <= 0)

(* C3: filter commutation fails for partial predicates. *)
let test_commutation_partial () =
  let p = Expr.(ge maybe (int 0L)) and q = Expr.(ge a (int 100L)) in
  let items = [ item ~a:0L "missing-1" ] in
  let pq =
    Eval.check_and_run Policy.(filter p >>> filter q) snap0 (set_exn items)
  in
  let qp =
    Eval.check_and_run Policy.(filter q >>> filter p) snap0 (set_exn items)
  in
  Alcotest.(check bool) "p first: missing feature" true (Result.is_error pq);
  Alcotest.check ids "q first: p never evaluated" []
    (Candidate_set.ids (Result.get_ok qp))

(* C4: filter fusion preserves success but can change the first error. *)
let test_fusion_error_identity () =
  let p = Expr.(ge maybe (int 0L)) and q = Expr.(ge maybe_b (int 0L)) in
  let items = [ item "nob-1"; item "missing-2" ] in
  let errs policy =
    match Eval.check_and_run policy snap0 (set_exn items) with
    | Error e -> e
    | Ok _ -> []
  in
  Alcotest.check (Alcotest.list error) "sequential: p fails on missing-2 first"
    [
      Error.Missing_feature
        { feature = "test.maybe"; candidate = Some "missing-2" };
    ]
    (errs Policy.(filter p >>> filter q));
  Alcotest.check (Alcotest.list error) "fused: q fails on nob-1 first"
    [
      Error.Missing_feature
        { feature = "test.maybe_b"; candidate = Some "nob-1" };
    ]
    (errs (Policy.filter (Expr.and_ p q)))

(* C5: same membership and consumption, different ordered proposals. *)
let test_rank_order_matters () =
  let set = section_10 () in
  let pack keys =
    ok_exn
      (Eval.check_and_run
         Policy.(
           rank keys
           >>> greedy_pack ~cost:(Expr.field I.memory)
                 ~budget:(Expr.ctx_field I.memory_available))
         I.snapshot set)
  in
  let by_priority = pack [ Policy.desc (Expr.field I.priority) ]
  and by_fifo = pack [ Policy.asc (Expr.field I.enqueue_seq) ] in
  Alcotest.(check int64)
    "same used"
    (Allocation.used by_priority)
    (Allocation.used by_fifo);
  Alcotest.check ids "priority order" [ "C"; "B" ] (Allocation.ids by_priority);
  Alcotest.check ids "FIFO order" [ "B"; "C" ] (Allocation.ids by_fifo)

(* C6: truncating a ranking before packing changes the policy. *)
let test_truncate_before_pack () =
  let set = section_10 () in
  let by_priority = [ Policy.desc (Expr.field I.priority) ] in
  let full =
    ok_exn
      (Eval.check_and_run
         Policy.(
           rank by_priority
           >>> greedy_pack ~cost:(Expr.field I.memory)
                 ~budget:(Expr.ctx_field I.memory_available))
         I.snapshot set)
  in
  let top1 =
    ok_exn
      (Eval.check_and_run Policy.(rank by_priority >>> take 1) I.snapshot set)
  in
  Alcotest.check ids "pack scans past A" [ "C"; "B" ] (Allocation.ids full);
  Alcotest.check ids "top-1 is A, which does not fit" [ "A" ]
    (Selection.ids top1)

(* C7: [if_ c p p] is not [p] when the condition can fail: the condition is
   evaluated even though both branches are the same. *)
let test_if_same_branches () =
  let p = Policy.filter Expr.true_ in
  let items = [ item "x" ] in
  let with_if =
    Eval.check_and_run
      Policy.(if_ Expr.(ge cap (ctx_int 0L)) p p)
      { cap = None } (set_exn items)
  in
  let without = Eval.check_and_run p { cap = None } (set_exn items) in
  Alcotest.(check bool)
    "if_ fails on the missing condition" true (Result.is_error with_if);
  Alcotest.(check bool) "p alone succeeds" true (Result.is_ok without)

let tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "C1 select-then-guard differs from filter-then-select"
      test_select_then_guard;
    t "C2 shared budget vs disjoint shares" test_shared_budget;
    t "C3 filter commutation needs total predicates" test_commutation_partial;
    t "C4 fusion can change the reported error" test_fusion_error_identity;
    t "C5 packing order is part of the decision" test_rank_order_matters;
    t "C6 truncating before packing changes the policy"
      test_truncate_before_pack;
    t "C7 if_ c p p differs from p when c can fail" test_if_same_branches;
  ]
