(* Laws of the ADR 0007 examples.
   - TB1: token bucket: in any window of L ticks, at most
     capacity + rate * L acceptances; TB2: tokens stay in [0, capacity].
   - RB1: retry with backoff agrees with a direct reference implementation.
   - AS1: the autoscaler picks clamp(ceil(current * metric / target), lo, hi).
   - Unit errors: a rate declared without "per tick" is rejected by check. *)

open Policy_algebra
module TB = Policy_algebra_examples.Token_bucket
module RB = Policy_algebra_examples.Retry_backoff
module AS = Policy_algebra_examples.Autoscaler
module G = QCheck.Gen

let test = QCheck.Test.make ~count:300

let checked p =
  match Stateful.check p with
  | Ok c -> c
  | Error es ->
      QCheck.Test.fail_reportf "check: %s"
        (String.concat "; " (List.map Error.to_string es))

(* Nondecreasing arrival times from nonnegative gaps. *)
let gen_times =
  G.(
    map
      (fun gaps ->
        List.rev
          (snd
             (List.fold_left
                (fun (t, acc) g -> (t + g, (t + g) :: acc))
                (0, []) gaps)))
      (list_size (int_range 0 40)
         (oneof_weighted [ (3, return 0); (2, int_range 1 3) ])))

let tb_laws =
  [
    test ~name:"TB1 TB2 token bucket window bound and token range"
      (QCheck.make G.(triple (int_range 1 4) (int_range 1 3) gen_times))
      (fun (capacity, rate, times) ->
        let c = checked TB.policy in
        let cap = Int64.of_int capacity and r = Int64.of_int rate in
        let arrivals =
          List.mapi (fun i t -> (Int64.of_int t, Printf.sprintf "r%d" i)) times
        in
        match
          Stateful.simulate c ~init:(TB.initial ~capacity:cap)
            (TB.arrivals ~capacity:cap ~rate:r arrivals)
        with
        | Error _ -> false
        | Ok h ->
            let in_range =
              List.for_all
                (fun (_, (m : TB.memory)) -> m.tokens >= 0L && m.tokens <= cap)
                h
            in
            let accepted =
              List.filteri
                (fun i _ -> Verdict.is_accepted (fst (List.nth h i)))
                times
            in
            let window_ok =
              List.for_all
                (fun s ->
                  List.for_all
                    (fun e ->
                      e < s
                      || List.length
                           (List.filter (fun a -> a >= s && a <= e) accepted)
                         <= capacity + (rate * (e - s)))
                    accepted)
                accepted
            in
            in_range && window_ok);
  ]

(* Direct reference for retry with backoff. *)
let rb_reference ~base ~cap ~max_attempts events =
  let _, out =
    List.fold_left
      (fun ((attempts, next_at, delay), acc) (now, succeeded) ->
        if succeeded then ((0L, now, base), false :: acc)
        else if now >= next_at && attempts < max_attempts then
          ( ( Int64.succ attempts,
              Int64.add now delay,
              min cap (Int64.mul delay 2L) ),
            true :: acc )
        else ((attempts, next_at, delay), false :: acc))
      ((0L, 0L, base), [])
      events
  in
  List.rev out

let rb_laws =
  [
    test ~name:"RB1 retry with backoff matches the reference"
      (QCheck.make
         G.(
           quad (int_range 1 4) (int_range 1 20) (int_range 1 6)
             (list_size (int_range 0 40)
                (pair (int_range 0 2)
                   (oneof_weighted [ (9, return false); (1, return true) ])))))
      (fun (base, cap, max_attempts, raw) ->
        let base = Int64.of_int base
        and cap = Int64.of_int cap
        and max_attempts = Int64.of_int max_attempts in
        let events =
          List.rev
            (snd
               (List.fold_left
                  (fun (t, acc) (g, ok) ->
                    (t + g, (Int64.of_int (t + g), ok) :: acc))
                  (0, []) raw))
        in
        let c = checked (RB.policy ~base ~cap ~max_attempts) in
        match
          Stateful.simulate c ~init:(RB.initial ~base) (RB.steps events)
        with
        | Error _ -> false
        | Ok h ->
            List.map (fun (v, _) -> Verdict.is_accepted v) h
            = rb_reference ~base ~cap ~max_attempts events);
  ]

let as_laws =
  [
    test ~name:"AS1 autoscaler is clamp(ceil(current * metric / target))"
      (QCheck.make
         G.(
           pair
             (triple (int_range 1 50) (int_range 0 2000) (int_range 1 1000))
             (pair (int_range 1 10) (int_range 0 30))))
      (fun ((current, metric, target), (lo, width)) ->
        let hi = lo + width in
        let desired = ((current * metric) + target - 1) / target in
        let expected = max lo (min hi desired) in
        let s =
          {
            AS.current = Int64.of_int current;
            metric = Int64.of_int metric;
            target = Int64.of_int target;
          }
        in
        match
          Eval.check_and_run AS.policy s
            (AS.range ~min:(Int64.of_int lo) ~max:(Int64.of_int hi))
        with
        | Ok sel -> Selection.ids sel = [ string_of_int expected ]
        | Error _ -> false);
  ]

let unit_tests =
  [
    Alcotest.test_case "token bucket rate must be per tick" `Quick (fun () ->
        (* The same refill written with a rate declared in tokens: tick * token
           is not token, so check reports a mismatch. *)
        let tokens = Expr.snapshot (Env.register TB.tokens_cell) in
        let bad_rate =
          Expr.snapshot
            (Env.lift_snapshot
               (Feature.snapshot ~namespace:"bucket" ~name:"bad_rate"
                  ~ty:Value.Int ~measure:TB.token (fun (_ : TB.snapshot) ->
                    Some 1L)))
        in
        let p =
          Stateful.make ~decide:Policy.id ~observe:Outcome.of_set
            ~transition:
              (Transition.set TB.tokens_cell
                 Expr.(add tokens (mul TB.now bad_rate)))
        in
        match Stateful.check p with
        | Error [ Error.Unit_mismatch _ ] -> ()
        | Error es ->
            Alcotest.fail (String.concat "; " (List.map Error.to_string es))
        | Ok _ -> Alcotest.fail "expected Unit_mismatch");
  ]

let properties =
  List.map QCheck_alcotest.to_alcotest (tb_laws @ rb_laws @ as_laws)
