(* Illustrative domain adapter: abstract jobs competing for a monetary
   budget. Different record types, field names and units from
   [Inference_requests]; the same core primitives. Synthetic values only. *)

open Policy_algebra

type job = {
  job_id : string;
  insertion_seq : int64;
  expected_minutes : int64;
  due_minute : int64;
  cost_credits : int64;
  urgency : int64;
}

type budget_snapshot = { revision : int64; credits_available : int64 }

let namespace = "work"
let minute = Value.Measure.Named "minute"
let credit = Value.Measure.Named "credit"

let int_feature name measure get =
  Feature.candidate ~namespace ~name ~ty:Value.Int ~measure
    (fun (_ : budget_snapshot) (j : job) -> Some (get j))

let insertion_seq =
  int_feature "insertion_seq" (Named "sequence") (fun j -> j.insertion_seq)

let expected =
  int_feature "expected_minutes" minute (fun j -> j.expected_minutes)

let due = int_feature "due_minute" minute (fun j -> j.due_minute)
let cost = int_feature "cost_credits" credit (fun j -> j.cost_credits)
let urgency = int_feature "urgency" Unitless (fun j -> j.urgency)

let credits_available =
  Feature.snapshot ~namespace ~name:"credits_available" ~ty:Value.Int
    ~measure:credit (fun s -> Some s.credits_available)

let features : (budget_snapshot, job) Acceptance.features =
  {
    sequence = Expr.field insertion_seq;
    duration = Expr.field expected;
    deadline = Expr.field due;
    priority = Expr.field urgency;
    cost = Expr.field cost;
    capacity = Expr.ctx_field credits_available;
  }

(* Jobs J1..J4 carry the same abstract values as requests A..D, with cost in
   credits where A..D had memory units. *)
let fixture =
  [
    {
      job_id = "J1";
      insertion_seq = 1L;
      expected_minutes = 7L;
      due_minute = 30L;
      cost_credits = 8L;
      urgency = 9L;
    };
    {
      job_id = "J2";
      insertion_seq = 2L;
      expected_minutes = 3L;
      due_minute = 25L;
      cost_credits = 3L;
      urgency = 3L;
    };
    {
      job_id = "J3";
      insertion_seq = 3L;
      expected_minutes = 3L;
      due_minute = 20L;
      cost_credits = 2L;
      urgency = 8L;
    };
    {
      job_id = "J4";
      insertion_seq = 4L;
      expected_minutes = 10L;
      due_minute = 40L;
      cost_credits = 6L;
      urgency = 5L;
    };
  ]

let snapshot = { revision = 7L; credits_available = 5L }
let candidates jobs = Candidate_set.of_list ~id:(fun j -> j.job_id) jobs
