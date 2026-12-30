open Policy_algebra
open Fixtures
module Acc = Policy_algebra_examples.Acceptance
module I = Policy_algebra_examples.Inference_requests
module W = Policy_algebra_examples.Work_allocation

(* README section 10.1, exactly. *)
let expected =
  [
    ("FIFO", "A");
    ("LIFO", "D");
    ("SJF, then queue sequence", "B");
    ("EDF", "C");
    ("Highest priority", "A");
    ("Filter(cost <= capacity)", "B, C");
    ("Filter(cost <= capacity) >> FIFO", "B");
    ("Filter(cost <= capacity) >> highest priority", "C");
    ("Filter(priority >= 5) >> Filter(cost <= capacity)", "C");
    ("Filter(cost <= capacity) >> Filter(priority >= 5)", "C");
    ("Rank priority desc >> Take(2)", "A, C");
    ( "Rank priority desc >> Greedy_pack(cost, capacity)",
      "C, B; used 5, remaining 0" );
    ( "Rank FIFO ascending >> Greedy_pack(cost, capacity)",
      "B, C; used 5, remaining 0" );
  ]

let results cases snap set =
  List.map
    (fun (c : _ Acc.case) ->
      ( c.name,
        match c.run snap set with
        | Ok s -> s
        | Error errs ->
            "ERROR " ^ String.concat "; " (List.map Error.to_string errs) ))
    cases

let pairs = Alcotest.(list (pair string string))

let test_inference_fixture () =
  match I.candidates I.fixture with
  | Error e -> Alcotest.fail (Error.to_string e)
  | Ok set ->
      Alcotest.check pairs "section 10.1" expected
        (results (Acc.cases I.features) I.snapshot set)

let job_to_request = function
  | "J1" -> "A"
  | "J2" -> "B"
  | "J3" -> "C"
  | "J4" -> "D"
  | s -> s

let test_cross_domain () =
  match W.candidates W.fixture with
  | Error e -> Alcotest.fail (Error.to_string e)
  | Ok set ->
      let renamed =
        List.map
          (fun (name, r) ->
            let r = Str_replace.map_tokens job_to_request r in
            (name, r))
          (results (Acc.cases W.features) W.snapshot set)
      in
      Alcotest.check pairs "same decisions, different domain" expected renamed

let test_trace () =
  let policy =
    Policy.(
      filter Expr.(le (field I.memory) (int 5L))
      >>> rank [ desc (Expr.field I.priority) ]
      >>> take 1)
  in
  let set = Result.get_ok (I.candidates I.fixture) in
  match Check.policy policy with
  | Error _ -> Alcotest.fail "check failed"
  | Ok checked -> (
      match Eval.run_traced checked I.snapshot set with
      | Error _ -> Alcotest.fail "evaluation failed"
      | Ok (sel, steps) ->
          Alcotest.check ids "decision" [ "C" ] (Selection.ids sel);
          Alcotest.(check string)
            "trace"
            "filter(memory_units <= 5): A rejected; B accepted; C accepted; D \
             rejected\n\
             rank(priority desc): C, B\n\
             take(1): C"
            (Eval.trace_to_string steps))

let test_inspect () =
  let p =
    Policy.(
      filter Expr.(le cost (ctx cap)) >>> rank [ desc a; asc b ] >>> take 1)
  in
  Alcotest.(check string)
    "pretty" "filter(cost <= cap) >> rank(a desc, b asc) >> take(1)"
    (Inspect.to_string p);
  Alcotest.(check (list string))
    "read set"
    [ "test.cost"; "test.cap"; "test.a"; "test.b" ]
    (List.map Feature.Id.to_string (Inspect.features p))

let test_unit_mismatch () =
  Alcotest.check (Alcotest.list error) "comparison across units"
    [
      Error.Unit_mismatch
        { node = "filter: a <= cost"; left = Unitless; right = resource };
    ]
    (run_errors (Policy.filter Expr.(le a cost)) snap0 [])

let test_literal_adopts_unit () =
  let s =
    run_exn
      (Policy.filter Expr.(le cost (int 3L)))
      snap0
      [ item ~cost:2L "x"; item ~cost:4L "y" ]
  in
  Alcotest.check ids "literal compared with a resource" [ "x" ]
    (Candidate_set.ids s)

let test_feature_conflict () =
  let a_in_ticks =
    int_feature ~measure:(Named "tick") "a" (fun it -> Some it.a)
  in
  match
    run_errors
      Policy.(filter Expr.(ge (field a_in_ticks) (int 0L)) >>> rank [ asc a ])
      snap0 []
  with
  | [ Error.Feature_conflict { first; second } ] ->
      Alcotest.(check string)
        "same name"
        (Feature.Id.to_string first)
        (Feature.Id.to_string second)
  | errs ->
      Alcotest.failf "unexpected: %s"
        (String.concat "; " (List.map Error.to_string errs))

let test_identity () =
  let p = Named.fifo ~sequence:a in
  let items = [ item ~a:2L "x"; item ~a:1L "y" ] in
  let sel p = Selection.ids (run_exn p snap0 items) in
  Alcotest.check ids "id >>> p" (sel p) (sel Policy.(id >>> p));
  Alcotest.check ids "p >>> id" (sel p) (sel Policy.(p >>> id))

(* Section 10.3: [Policy.(take 1 >>> rank [])] does not type-check, because
   take produces a Selection.t and rank consumes a Candidate_set.t. Likewise
   [Policy.rank [ asc Expr.true_ ]] is rejected: rank keys must be int64.
   A compile-failure test harness is deferred to Phase 4. *)

let tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "section 10.1 acceptance fixture" test_inference_fixture;
    t "second domain reuses the core" test_cross_domain;
    t "section 12.3 trace" test_trace;
    t "inspect" test_inspect;
    t "unit mismatch rejected" test_unit_mismatch;
    t "literal adopts unit" test_literal_adopts_unit;
    t "feature metadata conflict" test_feature_conflict;
    t "identity laws on an example" test_identity;
  ]
