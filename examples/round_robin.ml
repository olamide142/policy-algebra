(* Round robin as "least recently served" (ADR 0006).

   Memory: a table [last_served] from worker id to the tick it was last
   chosen. Decide: the worker served longest ago, ties by queue sequence; a
   worker never served reads the declared default -1, so it goes first.
   Transition: the chosen worker's entry becomes [now].

   Over a fixed set of n workers this serves each exactly once in every n
   consecutive steps. *)

open Policy_algebra

type worker = { name : string; seq : int64 }
type snapshot = { now : int64 }
type memory = { last_served : (string * int64) list }

let tick = Value.Measure.Named "tick"
let empty = { last_served = [] }
let schema = Memory.schema "round_robin"

let last_served =
  Memory.table ~schema ~name:"last_served" ~measure:tick
    ~find:(fun m id -> List.assoc_opt id m.last_served)
    ~set:(fun m id v ->
      { last_served = (id, v) :: List.remove_assoc id m.last_served })

let now =
  Env.lift_snapshot
    (Feature.snapshot ~namespace:"rr" ~name:"now" ~ty:Value.Int ~measure:tick
       (fun s -> Some s.now))

let seq =
  Env.lift
    (Feature.candidate ~namespace:"rr" ~name:"seq" ~ty:Value.Int
       ~measure:(Named "sequence") (fun (_ : snapshot) w -> Some w.seq))

let last = Env.table last_served ~id:(fun w -> w.name) ~default:(Some (-1L))

let policy =
  Stateful.make
    ~decide:
      Policy.(rank [ asc (Expr.field last); asc (Expr.field seq) ] >>> first)
    ~observe:Outcome.of_selection
    ~transition:(Transition.set_each last_served (Expr.snapshot now))

let workers names =
  Candidate_set.of_list
    ~id:(fun w -> w.name)
    (List.mapi (fun i name -> { name; seq = Int64.of_int i }) names)
