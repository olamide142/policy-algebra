(* Illustrative domain adapter: inference requests competing for memory.
   Not part of the core algebra. *)

open Policy_algebra

type request = {
  id : string;
  enqueue_seq : int64;
  arrival_tick : int64;
  estimate_ticks : int64;
  deadline_tick : int64;
  memory_units : int64;
  priority : int64;
}

type snapshot = { version : int64; now_tick : int64; memory_available : int64 }

let namespace = "inference"
let tick = Value.Measure.Named "tick"
let memory_unit = Value.Measure.Named "memory_unit"

let int_feature name measure get =
  Feature.candidate ~namespace ~name ~ty:Value.Int ~measure
    (fun (_ : snapshot) (r : request) -> Some (get r))

let enqueue_seq =
  int_feature "enqueue_seq" (Named "sequence") (fun r -> r.enqueue_seq)

let arrival = int_feature "arrival_tick" tick (fun r -> r.arrival_tick)
let estimate = int_feature "estimate_ticks" tick (fun r -> r.estimate_ticks)
let deadline = int_feature "deadline_tick" tick (fun r -> r.deadline_tick)
let memory = int_feature "memory_units" memory_unit (fun r -> r.memory_units)
let priority = int_feature "priority" Unitless (fun r -> r.priority)

let memory_available =
  Feature.snapshot ~namespace ~name:"memory_available" ~ty:Value.Int
    ~measure:memory_unit (fun s -> Some s.memory_available)

let now =
  Feature.snapshot ~namespace ~name:"now_tick" ~ty:Value.Int ~measure:tick
    (fun s -> Some s.now_tick)

let version =
  Feature.snapshot ~namespace ~name:"version" ~ty:Value.Int
    ~measure:(Named "version") (fun s -> Some s.version)

let features : (snapshot, request) Acceptance.features =
  {
    sequence = Expr.field enqueue_seq;
    duration = Expr.field estimate;
    deadline = Expr.field deadline;
    priority = Expr.field priority;
    cost = Expr.field memory;
    capacity = Expr.ctx_field memory_available;
  }

let request id enqueue_seq arrival_tick estimate_ticks deadline_tick priority
    memory_units =
  {
    id;
    enqueue_seq;
    arrival_tick;
    estimate_ticks;
    deadline_tick;
    memory_units;
    priority;
  }

(* README section 10.1. *)
let fixture =
  [
    request "A" 1L 10L 7L 30L 9L 8L;
    request "B" 2L 10L 3L 25L 3L 3L;
    request "C" 3L 12L 3L 20L 8L 2L;
    request "D" 4L 13L 10L 40L 5L 6L;
  ]

let snapshot = { version = 42L; now_tick = 15L; memory_available = 5L }
let candidates requests = Candidate_set.of_list ~id:(fun r -> r.id) requests
