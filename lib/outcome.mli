(** What a decision did, as seen by a stateful policy's transition.

    An outcome lists the selected candidates (in decision order) and whether the
    decision was accepted. The summarizers below are the only way to build one,
    so every outcome is derived from an actual decision. *)

type 'c t = private {
  selected : 'c Candidate_set.entry list;
  accepted : bool;
  value : int64 option;  (** The decision's number, for {!of_number}. *)
}

val of_set : 'c Candidate_set.t -> 'c t
(** Every candidate of the set is selected; accepted. *)

val of_selection : 'c Selection.t -> 'c t
(** The selection; accepted. *)

val of_allocation : 'c Allocation.t -> 'c t
(** The packed candidates; accepted. *)

val of_verdict : 'c Selection.t Verdict.t -> 'c t
(** [Accepted s] gives [s], accepted. [Rejected] gives no candidates, not
    accepted. *)

val of_number : int64 -> 'c t
(** A numeric decision ({!Policy.compute}): no candidates; accepted; the value
    is readable by transitions through {!Env.output}. *)

val selected_ids : 'c t -> string list
