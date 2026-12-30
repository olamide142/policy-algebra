(* Retry with capped exponential backoff (ADR 0007).

   Each step is an opportunity to retry one pending operation. The snapshot
   says whether the previous attempt has since succeeded (feedback arrives as
   data, not as a callback). Memory: [attempts], [next_at] (tick) and [delay]
   (tick).

   Decide: retry iff not succeeded, now >= next_at and attempts < max.
   Transition, in exclusive branches:
   - on success: attempts := 0, delay := base, next_at := now;
   - on an accepted retry: attempts := attempts + 1,
     next_at := now + delay, delay := min(cap, delay * 2).

   Guarantee (law RB1): between resets, the k-th and (k+1)-th attempts are
   at least min(cap, base * 2^(k-1)) ticks apart, and at most [max] attempts
   are made. *)

open Policy_algebra

type op = { id : string; seq : int64 }
type snapshot = { now : int64; succeeded : bool }
type memory = { attempts : int64; next_at : int64; delay : int64 }

let tick = Value.Measure.Named "tick"
let attempt = Value.Measure.Named "attempt"
let schema = Memory.schema "retry_backoff"
let cell name measure get set = Memory.register ~schema ~name ~measure ~get ~set

let attempts_cell =
  cell "attempts" attempt
    (fun m -> m.attempts)
    (fun m v -> { m with attempts = v })

let next_cell =
  cell "next_at" tick (fun m -> m.next_at) (fun m v -> { m with next_at = v })

let delay_cell =
  cell "delay" tick (fun m -> m.delay) (fun m v -> { m with delay = v })

let initial ~base = { attempts = 0L; next_at = 0L; delay = base }

let now =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~namespace:"retry" ~name:"now" ~ty:Value.Int
          ~measure:tick (fun s -> Some s.now)))

let succeeded =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~namespace:"retry" ~name:"succeeded" ~ty:Value.Bool
          ~measure:Unitless (fun s -> Some s.succeeded)))

let seq =
  Env.lift
    (Feature.candidate ~namespace:"retry" ~name:"seq" ~ty:Value.Int
       ~measure:(Named "sequence") (fun (_ : snapshot) o -> Some o.seq))

let policy ~base ~cap ~max_attempts =
  let attempts = Expr.snapshot (Env.register attempts_cell)
  and next_at = Expr.snapshot (Env.register next_cell)
  and delay = Expr.snapshot (Env.register delay_cell) in
  let retried =
    Expr.(
      and_
        (snapshot (Env.accepted ()))
        (ge (snapshot (Env.selected_count ())) (int 1L)))
  in
  Stateful.make
    ~decide:
      Policy.(
        if_
          Expr.(
            and_ (not_ succeeded)
              (and_ (ge now next_at) (lt attempts (int max_attempts))))
          (rank [ asc (Expr.field seq) ] >>> first >>> accept)
          (reject "backing off"))
    ~observe:Outcome.of_verdict
    ~transition:
      Transition.(
        all
          [
            when_ succeeded
              (all
                 [
                   set attempts_cell (Expr.int 0L);
                   set delay_cell (Expr.int base);
                   set next_cell now;
                 ]);
            when_ retried
              (all
                 [
                   set attempts_cell Expr.(add attempts (int 1L));
                   set next_cell Expr.(add now delay);
                   set delay_cell Expr.(min_ (int cap) (mul delay (int 2L)));
                 ]);
          ])

let steps events =
  List.map
    (fun (now, succeeded) ->
      ( { now; succeeded },
        Result.get_ok
          (Candidate_set.of_list
             ~id:(fun o -> o.id)
             [ { id = "op"; seq = 0L } ]) ))
    events
