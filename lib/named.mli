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

(** {1 Derived features}

    Built with checked arithmetic; overflow is an evaluation error. Units are
    checked by name only, so [now] and [arrival] must share a unit. *)

val waiting_time : now:('s, 'c) expr -> arrival:('s, 'c) expr -> ('s, 'c) expr
(** [now - arrival]. *)

val slack :
  deadline:('s, 'c) expr ->
  now:('s, 'c) expr ->
  remaining:('s, 'c) expr ->
  ('s, 'c) expr
(** [deadline - now - remaining]: how long a candidate can wait and still meet
    its deadline, if its remaining-work estimate is right. *)

(** {1 More named policies} *)

val oldest_waiting :
  now:('s, 'c) expr ->
  arrival:('s, 'c) expr ->
  sequence:('s, 'c) expr ->
  ('s, 'c) to_one
(** Longest waiting time, FIFO among ties. Not the same as FIFO: waiting time
    uses arrival timestamps, FIFO uses queue sequence. *)

val least_slack :
  deadline:('s, 'c) expr ->
  now:('s, 'c) expr ->
  remaining:('s, 'c) expr ->
  sequence:('s, 'c) expr ->
  ('s, 'c) to_one
(** Least laxity first, FIFO among ties. *)

val best_fit : capacity:('s, 'c) expr -> demand:('s, 'c) expr -> ('s, 'c) to_one
(** Placement: among candidates (resources) whose [capacity] covers the
    [demand], the one that leaves the least unused capacity. Typically [demand]
    is a snapshot feature (the item being placed). *)
