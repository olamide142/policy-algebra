(** Validated collections of distinct candidates.

    A candidate set has an explicit order (the order given at construction) and
    no two entries share an identity. Filtering preserves order. Identities are
    opaque strings compared byte-wise ([String.compare]); that order is the
    final tie-break of every ranking (see {!Ranked}). *)

type 'c entry = { id : string; value : 'c }
type !'c t

val of_list : id:('c -> string) -> 'c list -> ('c t, Error.t) result
(** Fails with {!Error.Duplicate_id} on the first repeated identity, in input
    order. *)

val of_entries : 'c entry list -> ('c t, Error.t) result
val empty : 'c t
val entries : 'c t -> 'c entry list
val ids : 'c t -> string list
val length : 'c t -> int

val filter :
  ('c entry -> (bool, Error.t) result) -> 'c t -> ('c t, Error.t) result
(** [filter p s] keeps the entries satisfying [p], in order. The predicate is
    applied left to right; the first error stops evaluation. *)
