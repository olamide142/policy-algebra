(** Ordered selections: a prefix of a ranking, proposed for action. A selection
    contains no duplicates and preserves ranking order. *)

type !'c t

val take : int -> 'c Ranked.t -> ('c t, Error.t) result
(** [take k r] is the first [min k (length r)] candidates of [r]. [k = 0] gives
    the empty selection. A negative [k] is {!Error.Invalid_parameter}. *)

val entries : 'c t -> 'c Candidate_set.entry list
val ids : 'c t -> string list
val length : 'c t -> int
