(** Single-resource allocations produced by greedy packing.

    Greedy packing scans a ranking in order and accepts each candidate whose
    nonnegative cost fits the remaining budget; others are skipped. It is a
    deterministic heuristic, {b not} an optimizer: it does not promise maximal
    utility, filled capacity or cardinality.

    Invariants (checked by {!verify}): [0 <= used <= budget],
    [used + remaining = budget], selected costs sum to [used], and the selected
    identities are a distinct subsequence of the ranking. *)

type decision =
  | Selected of { cost : int64 }
  | Skipped of { cost : int64; remaining : int64 }
      (** The cost exceeded the [remaining] budget at that point. *)

type !'c t

val greedy_pack :
  budget:int64 ->
  cost:('c Candidate_set.entry -> (int64, Error.t) result) ->
  'c Ranked.t ->
  ('c t, Error.t) result
(** The cost of {e every} ranked candidate is evaluated, including candidates
    that cannot fit. A negative budget is {!Error.Negative_budget}; a negative
    cost is {!Error.Negative_cost}. A zero cost is allowed. *)

val budget : 'c t -> int64
val used : 'c t -> int64
val remaining : 'c t -> int64
val selected : 'c t -> 'c Candidate_set.entry list
val ids : 'c t -> string list

val decisions : 'c t -> (string * decision) list
(** One decision per ranked candidate, in ranking order. *)

val verify : 'c t -> bool
(** Checks the invariants above (aggregate feasibility). *)
