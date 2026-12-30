(** Pure reference interpreter.

    Evaluation is deterministic and stateless relative to its snapshot and
    input. It never mutates the input and commits nothing: its result is a
    proposal for a caller to validate against authoritative state.

    Evaluation order: pipeline stages left to right; candidates in collection
    order; expressions left to right with short-circuit [and_]/[or_]. The first
    error stops evaluation and is returned. Rank keys are evaluated once per
    candidate before sorting. Every packing cost is evaluated.

    [if_] evaluates its condition once, then only the chosen branch. [both] runs
    its first component, then its second, on the same input.

    The trace is a diagnostic, not part of the decision: law tests compare
    decisions, never traces. *)

type step =
  | Filtered of { predicate : string; decisions : (string * bool) list }
      (** Each input candidate and whether it was retained, in input order. *)
  | Ranked_by of { keys : string; order : string list }
  | Took of { count : int; selected : string list }
  | Best_of of { keys : string; selected : string list }
  | Packed of {
      cost : string;
      budget : int64;
      decisions : (string * Allocation.decision) list;
      used : int64;
      remaining : int64;
    }
  | Packed_vector of {
      resources : Packing.resource list;
      decisions : (string * Packing.decision) list;
    }  (** A multi-resource {!Policy.pack}. *)
  | Branched of { condition : string; taken : bool }
      (** [taken] is the value of the condition: [true] ran the first branch. *)
  | Guarded of { guard : string; violations : string list }
  | Rejected_by of { reason : string }
  | Computed of { expr : string; value : int64 }
  | Aggregated of { aggregate : string; value : int64 }
  | Required of { requirement : string; value : int64; holds : bool }

val run : ('s, 'a, 'b) Check.checked -> 's -> 'a -> ('b, Error.t) result

val run_traced :
  ('s, 'a, 'b) Check.checked ->
  's ->
  'a ->
  ('b * step list, Error.t * step list) result
(** Like {!run}, also returning the steps completed (up to the error, if any).
*)

val check_and_run :
  ('s, 'a, 'b) Policy.t -> 's -> 'a -> ('b, Error.t list) result
(** {!Check.policy} then {!run}; an evaluation error is a one-element list. *)

val step_to_string : step -> string
val trace_to_string : step list -> string
