(** Totally ordered collections of distinct candidates.

    A ranking compares candidates lexicographically by their key values, each
    key ascending or descending, and finally by identity ascending
    ([String.compare]). The order is therefore total and deterministic on valid
    inputs, whatever the input order. Equal key values do not make candidates
    equal. A ranking with no keys orders by identity alone.

    Every candidate of the input appears exactly once: ranking is not selection.
    Key values are exact rationals ({!Value.Q}), compared by {!Value.Q.compare}:
    exactly, by 128-bit cross-multiplication, without negating or subtracting
    values, so extreme values cannot overflow. *)

type direction = Asc | Desc
type !'c t

val rank :
  directions:direction list ->
  keys:('c Candidate_set.entry -> (Value.Q.t list, Error.t) result) ->
  'c Candidate_set.t ->
  ('c t, Error.t) result
(** [keys] is evaluated exactly once per candidate, in set order, before any
    comparison. It must return one value per direction. *)

val best :
  directions:direction list ->
  keys:('c Candidate_set.entry -> (Value.Q.t list, Error.t) result) ->
  'c Candidate_set.t ->
  ('c Candidate_set.entry option, Error.t) result
(** The first candidate of [rank ~directions ~keys set], computed by one linear
    scan without sorting. It evaluates [keys] exactly as {!rank} does (once per
    candidate, in set order), so it fails with the same first error. [None] for
    an empty set. *)

val entries : 'c t -> 'c Candidate_set.entry list
val ids : 'c t -> string list
val length : 'c t -> int
