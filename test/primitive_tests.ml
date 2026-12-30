open Policy_algebra
open Fixtures

let test_duplicate_ids () =
  let r =
    Candidate_set.of_list ~id:(fun it -> it.id) [ item "x"; item "y"; item "x" ]
  in
  match r with
  | Ok _ -> Alcotest.fail "duplicate accepted"
  | Error e -> Alcotest.check error "first duplicate" (Error.Duplicate_id "x") e

let test_filter_order () =
  let s =
    run_exn
      (Policy.filter Expr.(ge a (int 2L)))
      snap0
      [ item ~a:3L "z"; item ~a:1L "y"; item ~a:2L "x" ]
  in
  Alcotest.check ids "subsequence in input order" [ "z"; "x" ]
    (Candidate_set.ids s)

let test_filter_empty () =
  let s = run_exn (Policy.filter Expr.true_) snap0 [] in
  Alcotest.check ids "empty in, empty out" [] (Candidate_set.ids s)

let test_filter_false () =
  let s = run_exn (Policy.filter Expr.false_) snap0 [ item "x"; item "y" ] in
  Alcotest.check ids "nothing retained" [] (Candidate_set.ids s)

let test_missing_feature () =
  let errs =
    run_errors
      (Policy.filter Expr.(ge maybe (int 0L)))
      snap0
      [ item "ok"; item "missing-1"; item "missing-2" ]
  in
  Alcotest.check (Alcotest.list error) "first missing candidate"
    [
      Error.Missing_feature
        { feature = "test.maybe"; candidate = Some "missing-1" };
    ]
    errs

let test_short_circuit () =
  let s =
    run_exn
      (Policy.filter Expr.(and_ false_ (ge maybe (int 0L))))
      snap0
      [ item "missing-1" ]
  in
  Alcotest.check ids "right operand never evaluated" [] (Candidate_set.ids s)

let test_missing_snapshot () =
  let errs =
    run_errors
      (Policy.filter Expr.(le cost (ctx cap)))
      { cap = None }
      [ item "x" ]
  in
  Alcotest.check (Alcotest.list error) "snapshot feature"
    [ Error.Missing_feature { feature = "test.cap"; candidate = None } ]
    errs

let rank_ids keys items = Ranked.ids (run_exn (Policy.rank keys) snap0 items)

let test_rank_ties_by_id () =
  Alcotest.check ids "equal keys ordered by id" [ "a"; "b"; "c" ]
    (rank_ids [ Policy.asc a ] [ item "b"; item "c"; item "a" ])

let test_rank_no_keys () =
  Alcotest.check ids "id order" [ "a"; "b"; "c" ]
    (rank_ids [] [ item ~a:9L "c"; item ~a:1L "a"; item "b" ])

let test_rank_lexicographic () =
  Alcotest.check ids "a desc, then b asc, then id" [ "p"; "r"; "q"; "s" ]
    (rank_ids
       [ Policy.desc a; Policy.asc b ]
       [
         item ~a:1L ~b:5L "q";
         item ~a:2L ~b:9L "r";
         item ~a:2L ~b:1L "p";
         item ~a:1L ~b:5L "s";
       ])

let test_rank_extremes () =
  let items =
    [
      item ~a:0L "zero";
      item ~a:Int64.max_int "max";
      item ~a:Int64.min_int "min";
      item ~a:(-1L) "neg";
    ]
  in
  Alcotest.check ids "ascending"
    [ "min"; "neg"; "zero"; "max" ]
    (rank_ids [ Policy.asc a ] items);
  Alcotest.check ids "descending, no overflow"
    [ "max"; "zero"; "neg"; "min" ]
    (rank_ids [ Policy.desc a ] items)

let take_ids k items =
  Selection.ids (run_exn Policy.(rank [ asc a ] >>> take k) snap0 items)

let three = [ item ~a:3L "x"; item ~a:1L "y"; item ~a:2L "z" ]

let test_take () =
  Alcotest.check ids "take 0" [] (take_ids 0 three);
  Alcotest.check ids "take 2" [ "y"; "z" ] (take_ids 2 three);
  Alcotest.check ids "take beyond length" [ "y"; "z"; "x" ] (take_ids 10 three);
  Alcotest.check ids "take from empty" [] (take_ids 1 [])

let test_take_negative () =
  let errs = run_errors Policy.(rank [] >>> take (-1)) snap0 three in
  Alcotest.check (Alcotest.list error) "rejected by check"
    [
      Error.Invalid_parameter
        { node = "take"; reason = "count must be nonnegative, got -1" };
    ]
    errs

let test_same_timestamp () =
  let module I = Policy_algebra_examples.Inference_requests in
  let r id seq =
    { (List.hd I.fixture) with id; enqueue_seq = seq; arrival_tick = 10L }
  in
  match I.candidates [ r "late" 2L; r "early" 1L ] with
  | Error e -> Alcotest.fail (Error.to_string e)
  | Ok set -> (
      match
        Eval.check_and_run
          (Named.fifo ~sequence:(Expr.field I.enqueue_seq))
          I.snapshot set
      with
      | Ok s ->
          Alcotest.check ids "FIFO uses sequence, not timestamp" [ "early" ]
            (Selection.ids s)
      | Error _ -> Alcotest.fail "unexpected error")

let tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "duplicate ids rejected" test_duplicate_ids;
    t "filter preserves order" test_filter_order;
    t "filter of empty set" test_filter_empty;
    t "filter false" test_filter_false;
    t "missing candidate feature" test_missing_feature;
    t "and_ short-circuits" test_short_circuit;
    t "missing snapshot feature" test_missing_snapshot;
    t "rank ties broken by id" test_rank_ties_by_id;
    t "rank with no keys" test_rank_no_keys;
    t "rank lexicographic" test_rank_lexicographic;
    t "rank extreme int64 values" test_rank_extremes;
    t "take sizes" test_take;
    t "take negative" test_take_negative;
    t "identical timestamps, distinct sequence" test_same_timestamp;
  ]
