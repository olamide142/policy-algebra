(* Unit tests for the Phase 5a vocabulary: checked arithmetic, context
   expressions, if_, both / partition, guard / accept / reject, proposals,
   and the named policies built from them. *)

open Policy_algebra
open Fixtures
module I = Policy_algebra_examples.Inference_requests

let errors = Alcotest.list error
let fixture_set () = Result.get_ok (I.candidates I.fixture)

let run_fixture policy =
  match Eval.check_and_run policy I.snapshot (fixture_set ()) with
  | Ok v -> v
  | Error errs ->
      Alcotest.failf "unexpected: %s"
        (String.concat "; " (List.map Error.to_string errs))

let now = Expr.snapshot I.now
let field = Expr.field

(* ---------- Arithmetic ---------- *)

let test_waiting_and_slack () =
  (* now = 15. Waiting: A 5, B 5, C 3, D 2. Slack (deadline - now -
     estimate): A 8, B 7, C 2, D 15. *)
  let oldest =
    Named.oldest_waiting ~now ~arrival:(field I.arrival)
      ~sequence:(field I.enqueue_seq)
  in
  Alcotest.check ids "oldest waiting: A and B tie at 5, A queued first" [ "A" ]
    (Selection.ids (run_fixture oldest));
  let least =
    Named.least_slack ~deadline:(field I.deadline) ~now
      ~remaining:(field I.estimate) ~sequence:(field I.enqueue_seq)
  in
  Alcotest.check ids "least slack" [ "C" ] (Selection.ids (run_fixture least));
  let by_slack =
    Policy.rank
      [
        Policy.asc
          (Named.slack ~deadline:(field I.deadline) ~now
             ~remaining:(field I.estimate));
      ]
  in
  Alcotest.check ids "full slack order" [ "C"; "B"; "A"; "D" ]
    (Ranked.ids (run_fixture by_slack))

let test_overflow () =
  let p = Policy.filter Expr.(ge (add a (int 1L)) (int 0L)) in
  Alcotest.check errors "max_int + 1"
    [ Error.Overflow { expr = "(a + 1)"; candidate = Some "big" } ]
    (run_errors p snap0 [ item ~a:1L "ok"; item ~a:Int64.max_int "big" ]);
  let q = Policy.filter Expr.(ge (sub a (int 1L)) (int 0L)) in
  Alcotest.check errors "min_int - 1"
    [ Error.Overflow { expr = "(a - 1)"; candidate = Some "small" } ]
    (run_errors q snap0 [ item ~a:Int64.min_int "small" ])

let test_min_max () =
  let p =
    Policy.rank [ Policy.asc Expr.(min_ a b); Policy.desc Expr.(max_ a b) ]
  in
  Alcotest.check ids "min asc, then max desc" [ "y"; "x"; "z" ]
    (Ranked.ids
       (run_exn p snap0
          [ item ~a:1L ~b:5L "x"; item ~a:9L ~b:1L "y"; item ~a:2L ~b:2L "z" ]));
  let extremes = Policy.filter Expr.(eq (max_ a (int Int64.min_int)) a) in
  Alcotest.check ids "min/max never overflow" [ "m" ]
    (Candidate_set.ids (run_exn extremes snap0 [ item ~a:Int64.min_int "m" ]))

let test_arith_units () =
  Alcotest.check errors "a + cost mixes units"
    [
      Error.Unit_mismatch
        { node = "filter: (a + cost)"; left = Unitless; right = resource };
    ]
    (run_errors (Policy.filter Expr.(ge (add a cost) (int 0L))) snap0 []);
  Alcotest.check errors "arithmetic result carries its unit"
    [
      Error.Unit_mismatch
        { node = "filter: (cost + 1) <= a"; left = resource; right = Unitless };
    ]
    (run_errors (Policy.filter Expr.(le (add cost (int 1L)) a)) snap0 [])

let test_context_arithmetic_budget () =
  (* Budget = cap - 2 = 3, evaluated once from the snapshot. *)
  let p =
    Policy.(
      rank [ asc a ] >>> greedy_pack ~cost ~budget:Expr.(sub cap (ctx_int 2L)))
  in
  let al =
    run_exn p snap0
      [
        item ~a:1L ~cost:2L "x";
        item ~a:2L ~cost:2L "y";
        item ~a:3L ~cost:1L "z";
      ]
  in
  Alcotest.check ids "packs within 3" [ "x"; "z" ] (Allocation.ids al);
  Alcotest.(check int64) "budget" 3L (Allocation.budget al)

(* ---------- Conditional ---------- *)

let gate =
  Policy.(
    if_
      Expr.(ge cap (ctx_int 1L))
      (rank [ asc a ] >>> first >>> accept)
      (reject "no capacity"))

let verdict_ids = function
  | Verdict.Accepted s -> Selection.ids s
  | Rejected _ -> [ "<rejected>" ]

let test_if_branches () =
  let items = [ item ~a:2L "x"; item ~a:1L "y" ] in
  Alcotest.check ids "capacity available: first branch" [ "y" ]
    (verdict_ids (run_exn gate snap0 items));
  match run_exn gate { cap = Some 0L } items with
  | Verdict.Rejected { reason = "no capacity"; violations = [] } -> ()
  | v ->
      Alcotest.failf "expected rejection, got %s"
        (Verdict.to_string (fun s -> String.concat ", " (Selection.ids s)) v)

let test_if_missing_condition () =
  Alcotest.check errors "condition reads a missing snapshot feature"
    [ Error.Missing_feature { feature = "test.cap"; candidate = None } ]
    (run_errors gate { cap = None } [ item "x" ])

let test_if_trace () =
  let checked = Result.get_ok (Check.policy gate) in
  match Eval.run_traced checked { cap = Some 0L } (set_exn [ item "x" ]) with
  | Error _ -> Alcotest.fail "unexpected error"
  | Ok (_, steps) ->
      Alcotest.(check string)
        "trace" "if(cap >= 1): false, second branch\nreject: no capacity"
        (Eval.trace_to_string steps)

(* ---------- Product and partition ---------- *)

let test_partition () =
  let fits = Expr.(le (field I.memory) (ctx (ctx_field I.memory_available))) in
  let accepted, rejected = run_fixture (Policy.partition fits) in
  Alcotest.check ids "accepted" [ "B"; "C" ] (Candidate_set.ids accepted);
  Alcotest.check ids "rejected" [ "A"; "D" ] (Candidate_set.ids rejected);
  let then_rank =
    Policy.(
      partition fits >>> fst_ >>> rank [ desc (field I.priority) ] >>> first)
  in
  Alcotest.check ids "continue with the accepted part" [ "C" ]
    (Selection.ids (run_fixture then_rank))

let test_both () =
  let fifo = Named.fifo ~sequence:(field I.enqueue_seq) in
  let edf =
    Named.edf ~deadline:(field I.deadline) ~sequence:(field I.enqueue_seq)
  in
  let x, y = run_fixture (Policy.both fifo edf) in
  Alcotest.check ids "first component" [ "A" ] (Selection.ids x);
  Alcotest.check ids "second component" [ "C" ] (Selection.ids y);
  Alcotest.check ids "snd_" [ "C" ]
    (Selection.ids (run_fixture Policy.(both fifo edf >>> snd_)))

(* ---------- Guard, accept, reject ---------- *)

let test_guard_section_8_3 () =
  (* README 8.3, now expressible inside the algebra: guarding the best
     candidate rejects it; it does not find the next best. *)
  let fits = Expr.(le (field I.memory) (ctx (ctx_field I.memory_available))) in
  let top =
    Named.highest_priority ~priority:(field I.priority)
      ~sequence:(field I.enqueue_seq)
  in
  (match run_fixture Policy.(top >>> guard fits) with
  | Verdict.Rejected { violations; _ } ->
      Alcotest.check ids "A violates" [ "A" ] violations
  | Accepted _ -> Alcotest.fail "guard should reject A");
  Alcotest.check ids "filter first, then accept" [ "C" ]
    (verdict_ids (run_fixture Policy.(filter fits >>> top >>> accept)))

let test_guard_empty () =
  let p = Policy.(rank [] >>> take 0 >>> guard Expr.false_) in
  Alcotest.check ids "an empty selection passes any guard" []
    (verdict_ids (run_exn p snap0 [ item "x" ]))

let test_guard_error () =
  let p =
    Policy.(rank [ asc a ] >>> take 2 >>> guard Expr.(ge maybe (int 0L)))
  in
  Alcotest.check errors "guard predicate error"
    [
      Error.Missing_feature
        { feature = "test.maybe"; candidate = Some "missing-x" };
    ]
    (run_errors p snap0
       [ item ~a:1L "ok"; item ~a:2L "missing-x"; item ~a:3L "missing-z" ])

(* ---------- Proposal ---------- *)

let test_proposal () =
  let fits = Expr.(le (field I.memory) (ctx (ctx_field I.memory_available))) in
  let p = Policy.(filter fits >>> rank [ desc (field I.priority) ] >>> first) in
  let checked = Result.get_ok (Check.policy p) in
  match
    Proposal.make ~version:(Expr.ctx_field I.version) checked I.snapshot
      (fixture_set ())
  with
  | Error (e, _) -> Alcotest.fail (Error.to_string e)
  | Ok prop -> (
      Alcotest.(check int64)
        "stamped with snapshot version" 42L prop.snapshot_version;
      Alcotest.check ids "decision" [ "C" ] (Selection.ids prop.decision);
      Alcotest.(check (list string))
        "read set"
        [
          "inference.memory_units";
          "inference.memory_available";
          "inference.priority";
        ]
        prop.reads;
      Alcotest.(check bool)
        "valid at version 42" true
        (Result.is_ok (Proposal.validate ~current_version:42L prop));
      match Proposal.validate ~current_version:43L prop with
      | Error e ->
          Alcotest.check error "stale at version 43"
            (Error.Stale_snapshot { proposed = 42L; current = 43L })
            e
      | Ok _ -> Alcotest.fail "stale proposal accepted")

(* ---------- Placement ---------- *)

let test_best_fit () =
  (* Resources with free capacity [a]; place an item of size cap = 5. *)
  let free = int_feature ~measure:resource "free" (fun it -> Some it.a) in
  let p = Named.best_fit ~capacity:(Expr.field free) ~demand:(Expr.ctx cap) in
  let resources =
    [
      item ~a:3L "small";
      item ~a:9L "large";
      item ~a:6L "snug";
      item ~a:7L "medium";
    ]
  in
  Alcotest.check ids "least leftover among those that fit" [ "snug" ]
    (Selection.ids (run_exn p snap0 resources));
  Alcotest.check ids "nothing fits" []
    (Selection.ids (run_exn p { cap = Some 10L } resources))

(* ---------- Rewrites inside branches ---------- *)

let test_simplify_descends () =
  let top = Policy.(rank [ asc a ] >>> take 1) in
  let p =
    Policy.(
      if_
        Expr.(ge cap (ctx_int 1L))
        (filter Expr.true_ >>> top)
        (both (filter Expr.(ge a (int 0L)) >>> filter Expr.(le a (int 9L))) top
        >>> snd_))
  in
  Alcotest.(check string)
    "rewrites apply inside if_ and both"
    "if(cap >= 1, best(a asc), both(filter((a >= 0 && a <= 9)), best(a asc)) \
     >> snd)"
    (Inspect.to_string (Rewrite.simplify ~preserve:Decision_and_success p));
  Alcotest.(check string)
    "exact strength keeps the filters apart"
    "if(cap >= 1, best(a asc), both(filter(a >= 0) >> filter(a <= 9), best(a \
     asc)) >> snd)"
    (Inspect.to_string (Rewrite.simplify ~preserve:Exact p))

let tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "waiting time and slack" test_waiting_and_slack;
    t "checked overflow" test_overflow;
    t "min and max" test_min_max;
    t "arithmetic unit checks" test_arith_units;
    t "context arithmetic as budget" test_context_arithmetic_budget;
    t "if_ picks a branch" test_if_branches;
    t "if_ with missing condition" test_if_missing_condition;
    t "if_ trace" test_if_trace;
    t "partition" test_partition;
    t "both, fst_, snd_" test_both;
    t "guard: README 8.3 inside the algebra" test_guard_section_8_3;
    t "guard on empty selection" test_guard_empty;
    t "guard evaluation error" test_guard_error;
    t "proposal version and staleness" test_proposal;
    t "best fit placement" test_best_fit;
    t "simplify descends into branches" test_simplify_descends;
  ]
