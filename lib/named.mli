(** Named policies, built only from generic primitives.

    Each takes the features it orders by as expressions, supplied by a domain
    adapter; none contains domain-specific logic. All return the single best
    candidate as a {!Selection.t} (empty if there are no candidates). Identity
    ascending is always the final tie-break. *)

type ('s, 'c) expr = ('s, 'c, int64) Expr.t
type ('s, 'c) to_one = ('s, 'c Candidate_set.t, 'c Selection.t) Policy.t

val fifo : sequence:('s, 'c) expr -> ('s, 'c) to_one
(** [rank [asc sequence] >>> take 1]: insertion order into one queue. *)

val lifo : sequence:('s, 'c) expr -> ('s, 'c) to_one
(** [rank [desc sequence] >>> take 1]. *)

val sjf : duration:('s, 'c) expr -> sequence:('s, 'c) expr -> ('s, 'c) to_one
(** Shortest estimated duration, FIFO among ties. *)

val edf : deadline:('s, 'c) expr -> sequence:('s, 'c) expr -> ('s, 'c) to_one
(** Earliest deadline, FIFO among ties. *)

val highest_priority :
  priority:('s, 'c) expr -> sequence:('s, 'c) expr -> ('s, 'c) to_one
(** Highest priority, FIFO among ties. *)

val argmin : key:('s, 'c) expr -> ('s, 'c) to_one
(** [rank [asc key] >>> take 1]. *)

val argmax : key:('s, 'c) expr -> ('s, 'c) to_one
(** [rank [desc key] >>> take 1]. *)
