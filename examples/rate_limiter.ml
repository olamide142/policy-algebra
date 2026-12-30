(* Rate limiting with the generic cell rate algorithm (GCRA; ADR 0006).

   Memory: one register [tat], the theoretical arrival time, in ticks.
   Parameters: [interval] T (ticks per request at the sustained rate) and
   [burst] B; tolerance tau = (B - 1) * T, computed here once because the
   algebra has no multiplication.

   A request at time [now] conforms iff tat <= now + tau. On acceptance,
   tat := max(tat, now) + T; on rejection memory is unchanged. Guarantee:
   accepted requests at times a_i (in order) satisfy
   a_j - a_i >= (j - i - (B - 1)) * T for all i < j. *)

open Policy_algebra

type request = { id : string; seq : int64 }
type snapshot = { now : int64 }
type memory = { tat : int64 }

let tick = Value.Measure.Named "tick"
let empty = { tat = 0L }
let schema = Memory.schema "rate_limiter"

let tat_cell =
  Memory.register ~schema ~name:"tat" ~measure:tick
    ~get:(fun m -> m.tat)
    ~set:(fun _ v -> { tat = v })

let now =
  Env.lift_snapshot
    (Feature.snapshot ~namespace:"limiter" ~name:"now" ~ty:Value.Int
       ~measure:tick (fun s -> Some s.now))

let seq =
  Env.lift
    (Feature.candidate ~namespace:"limiter" ~name:"seq" ~ty:Value.Int
       ~measure:(Named "sequence") (fun (_ : snapshot) r -> Some r.seq))

let policy ~interval ~burst =
  let tolerance = Int64.mul (Int64.of_int (burst - 1)) interval in
  let tat = Expr.snapshot (Env.register tat_cell) and now = Expr.snapshot now in
  Stateful.make
    ~decide:
      Policy.(
        if_
          Expr.(le tat (add now (int tolerance)))
          (rank [ asc (Expr.field seq) ] >>> first >>> accept)
          (reject "rate limited"))
    ~observe:Outcome.of_verdict
    ~transition:
      Transition.(
        when_
          (Expr.snapshot (Env.accepted ()))
          (set tat_cell Expr.(add (max_ tat now) (int interval))))

let request id = { id; seq = 0L }

let arrivals ids_at =
  List.map
    (fun (t, id) ->
      ( { now = t },
        Result.get_ok (Candidate_set.of_list ~id:(fun r -> r.id) [ request id ])
      ))
    ids_at
