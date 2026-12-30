open Policy_algebra
open Fixtures

let pack ?(keys = [ Policy.asc a ]) ?(budget = cap) () =
  Policy.(rank keys >>> greedy_pack ~cost ~budget)

let alloc_exn ?budget snap items =
  let al = run_exn (pack ?budget ()) snap items in
  Alcotest.(check bool) "invariants hold" true (Allocation.verify al);
  al

let check_alloc name al expected_ids used remaining =
  Alcotest.check ids (name ^ ": ids") expected_ids (Allocation.ids al);
  Alcotest.(check int64) (name ^ ": used") used (Allocation.used al);
  Alcotest.(check int64)
    (name ^ ": remaining") remaining (Allocation.remaining al)

let test_empty () = check_alloc "empty" (alloc_exn snap0 []) [] 0L 5L

let test_all_infeasible () =
  check_alloc "all too large"
    (alloc_exn snap0 [ item ~cost:6L "x"; item ~cost:9L "y" ])
    [] 0L 5L

let test_zero_cost () =
  check_alloc "zero cost fits a zero budget"
    (alloc_exn { cap = Some 0L }
       [ item ~a:1L ~cost:0L "free"; item ~a:2L ~cost:1L "paid" ])
    [ "free" ] 0L 0L

let test_exact_fit () =
  check_alloc "exact fit"
    (alloc_exn snap0 [ item ~a:1L ~cost:2L "x"; item ~a:2L ~cost:3L "y" ])
    [ "x"; "y" ] 5L 0L

let test_skips_and_continues () =
  let al =
    alloc_exn snap0
      [
        item ~a:1L ~cost:4L "x";
        item ~a:2L ~cost:3L "y";
        item ~a:3L ~cost:1L "z";
      ]
  in
  check_alloc "skip then continue" al [ "x"; "z" ] 5L 0L;
  match Allocation.decisions al with
  | [
   ("x", Selected _);
   ("y", Skipped { cost = 3L; remaining = 1L });
   ("z", Selected _);
  ] ->
      ()
  | _ -> Alcotest.fail "unexpected decision log"

let test_negative_cost () =
  Alcotest.check (Alcotest.list error) "negative cost"
    [ Error.Negative_cost { candidate = "y"; cost = -1L } ]
    (run_errors (pack ()) snap0
       [ item ~a:1L ~cost:1L "x"; item ~a:2L ~cost:(-1L) "y" ])

let test_cost_checked_after_exhaustion () =
  (* The budget is used up by "x", but "missing-z" must still be costed. *)
  let fmaybe_cost =
    int_feature ~measure:resource "maybe_cost" (fun it ->
        if String.starts_with ~prefix:"missing" it.id then None
        else Some it.cost)
  in
  let p =
    Policy.(
      rank [ asc a ] >>> greedy_pack ~cost:(Expr.field fmaybe_cost) ~budget:cap)
  in
  Alcotest.check (Alcotest.list error) "every cost is evaluated"
    [
      Error.Missing_feature
        { feature = "test.maybe_cost"; candidate = Some "missing-z" };
    ]
    (run_errors p snap0
       [ item ~a:1L ~cost:5L "x"; item ~a:2L ~cost:9L "missing-z" ])

let test_negative_snapshot_budget () =
  Alcotest.check (Alcotest.list error) "negative evaluated budget"
    [ Error.Negative_budget (-1L) ]
    (run_errors (pack ()) { cap = Some (-1L) } [ item "x" ])

let test_negative_literal_budget () =
  Alcotest.check (Alcotest.list error)
    "negative literal budget, rejected by check"
    [
      Error.Invalid_parameter
        { node = "greedy_pack"; reason = "budget must be nonnegative, got -3" };
    ]
    (run_errors (pack ~budget:(Expr.ctx_int (-3L)) ()) snap0 [])

let test_budget_unit_mismatch () =
  let p = Policy.(rank [] >>> greedy_pack ~cost:a ~budget:cap) in
  Alcotest.check (Alcotest.list error) "cost and budget units differ"
    [
      Error.Unit_mismatch
        { node = "greedy_pack"; left = Unitless; right = resource };
    ]
    (run_errors p snap0 [])

let test_large_values () =
  check_alloc "max_int budget and cost"
    (alloc_exn
       { cap = Some Int64.max_int }
       [
         item ~a:1L ~cost:Int64.max_int "x";
         item ~a:2L ~cost:0L "y";
         item ~a:3L ~cost:1L "z";
       ])
    [ "x"; "y" ] Int64.max_int 0L

let tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "empty set" test_empty;
    t "all infeasible" test_all_infeasible;
    t "zero-cost candidate" test_zero_cost;
    t "exact fit" test_exact_fit;
    t "skip records reason and scan continues" test_skips_and_continues;
    t "negative cost" test_negative_cost;
    t "costs checked after budget exhausted" test_cost_checked_after_exhaustion;
    t "negative snapshot budget" test_negative_snapshot_budget;
    t "negative literal budget" test_negative_literal_budget;
    t "cost/budget unit mismatch" test_budget_unit_mismatch;
    t "extreme int64 budget" test_large_values;
  ]
