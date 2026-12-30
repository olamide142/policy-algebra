(* Token-bucket rate limiting (ADR 0007), with unit-checked refill.

   Memory: registers [tokens] (unit token) and [last] (tick), the time of the
   previous step. Configuration comes from the snapshot, with declared units:
   [capacity] in tokens and [rate] in tokens per tick. Then

     available = min(capacity, tokens + (now - last) * rate)

   has unit token, which Check verifies: tick * token/tick = token. A request
   is accepted iff available >= 1, consuming one token. Every step records
   [last := now], so time must not go backwards.

   Guarantee (law TB1): in any window of L ticks, at most
   capacity + rate * L requests are accepted. *)

open Policy_algebra

type request = { id : string; seq : int64 }
type snapshot = { now : int64; capacity : int64; rate : int64 }
type memory = { tokens : int64; last : int64 }

let tick = Value.Measure.Named "tick"
let token = Value.Measure.Named "token"
let initial ~capacity = { tokens = capacity; last = 0L }
let schema = Memory.schema "token_bucket"

let tokens_cell =
  Memory.register ~schema ~name:"tokens" ~measure:token
    ~get:(fun m -> m.tokens)
    ~set:(fun m v -> { m with tokens = v })

let last_cell =
  Memory.register ~schema ~name:"last" ~measure:tick
    ~get:(fun m -> m.last)
    ~set:(fun m v -> { m with last = v })

let config name measure get =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~namespace:"bucket" ~name ~ty:Value.Int ~measure
          (fun s -> Some (get s))))

let now = config "now" tick (fun s -> s.now)
let capacity = config "capacity" token (fun s -> s.capacity)
let rate = config "rate" (Value.Measure.per token tick) (fun s -> s.rate)

let seq =
  Env.lift
    (Feature.candidate ~namespace:"bucket" ~name:"seq" ~ty:Value.Int
       ~measure:(Named "sequence") (fun (_ : snapshot) r -> Some r.seq))

let available =
  let tokens = Expr.snapshot (Env.register tokens_cell)
  and last = Expr.snapshot (Env.register last_cell) in
  Expr.(min_ capacity (add tokens (mul (sub now last) rate)))

let policy =
  let accepted = Expr.snapshot (Env.accepted ()) in
  Stateful.make
    ~decide:
      Policy.(
        if_
          Expr.(ge available (int 1L))
          (rank [ asc (Expr.field seq) ] >>> first >>> accept)
          (reject "rate limited"))
    ~observe:Outcome.of_verdict
    ~transition:
      Transition.(
        all
          [
            set last_cell now;
            when_ accepted (set tokens_cell Expr.(sub available (int 1L)));
            when_ (Expr.not_ accepted) (set tokens_cell available);
          ])

let arrivals ~capacity ~rate ids_at =
  List.map
    (fun (t, id) ->
      ( { now = t; capacity; rate },
        Result.get_ok
          (Candidate_set.of_list ~id:(fun r -> r.id) [ { id; seq = 0L } ]) ))
    ids_at
