(** Multi-resource allocations produced by vector greedy packing
    ([docs/multi-resource.md], ADR 0014).

    There are [k] named resources, each with a nonnegative budget [b_r], and
    each candidate has a nonnegative cost [c_r] in every resource. Packing scans
    a ranking in order and accepts a candidate exactly when it fits every
    resource: [c_r <= remaining_r] for all [r]. Accepted costs are subtracted; a
    skipped candidate records the resources that blocked it. The result is
    feasible ([A·x <= b] for the 0/1 selection vector [x]).

    Like single-resource {!Allocation}, this is a deterministic online
    heuristic, {b not} an optimizer: it does not maximize the number of
    candidates, utility or utilization, and it is not a fair-share policy. A
    one-resource packing selects exactly what {!Allocation.greedy_pack} selects
    (law MR2).

    Invariants (checked by {!verify}): for every resource,
    [0 <= used <= budget], [used + remaining = budget] and the selected costs
    sum to [used]; every skipped candidate was blocked by at least one resource;
    the selected identities are a distinct subsequence of the ranking. *)

type decision =
  | Selected of { costs : int64 list }  (** One cost per resource. *)
  | Skipped of { costs : int64 list; blocking : string list }
      (** The resources whose cost exceeded what remained, in resource order.
          Never empty. *)

type resource = {
  name : string;
  budget : int64;
  used : int64;
  remaining : int64;
}

type !'c t

val pack :
  budgets:(string * int64) list ->
  costs:('c Candidate_set.entry -> (int64 list, Error.t) result) ->
  'c Ranked.t ->
  ('c t, Error.t) result
(** [costs] must return one cost per budget, in the same order. Every ranked
    candidate's costs are evaluated, including candidates that cannot fit. A
    negative budget is {!Error.Negative_budget}; a negative cost is
    {!Error.Negative_cost}. Resource names must be distinct and there must be at
    least one ({!Error.Invalid_parameter}); {!Check} rejects such policies
    statically. *)

val resources : 'c t -> resource list
(** In declaration order. *)

val selected : 'c t -> 'c Candidate_set.entry list
val ids : 'c t -> string list

val decisions : 'c t -> (string * decision) list
(** One decision per ranked candidate, in ranking order. *)

val verify : 'c t -> bool
(** Checks the invariants above from the stored decisions alone. *)
