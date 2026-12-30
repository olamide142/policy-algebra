(** Typed feature keys.

    A feature is a named, typed observation that a domain adapter supplies. Its
    identity is its [namespace] and [name], together with declared metadata
    (scope, value type, unit). The getter closure is {b not} part of its
    identity and is never compared or serialized.

    - A {e candidate} feature reads a value from a snapshot and a candidate.
    - A {e snapshot} feature reads a value from the snapshot only. Snapshot
      features are used for context quantities such as a shared capacity, so
      that such a quantity can never depend on an individual candidate.

    A getter returns [None] when the value is missing; evaluation reports this
    as {!Error.Missing_feature}. Missing values are never defaulted. Getters are
    assumed pure: same snapshot and candidate, same answer. *)

type scope = Candidate | Snapshot

module Id : sig
  type t = private {
    namespace : string;
    name : string;
    scope : scope;
    ty : string;
    measure : Value.Measure.t;
  }

  val equal : t -> t -> bool
  (** Equal names and equal metadata. *)

  val same_name : t -> t -> bool
  (** Equal namespace and name, regardless of metadata. *)

  val to_string : t -> string
  (** ["namespace.name"]. *)
end

type ('s, 'c, 'a) t
(** A feature of candidates ['c] observed under snapshot ['s], of type ['a]. *)

type ('s, 'a) snapshot
(** A feature of snapshot ['s] alone, of type ['a]. *)

val candidate :
  namespace:string ->
  name:string ->
  ty:'a Value.ty ->
  measure:Value.Measure.t ->
  ('s -> 'c -> 'a option) ->
  ('s, 'c, 'a) t

val snapshot :
  namespace:string ->
  name:string ->
  ty:'a Value.ty ->
  measure:Value.Measure.t ->
  ('s -> 'a option) ->
  ('s, 'a) snapshot

val contramap : ('t -> 's) -> ('s, 'c, 'a) t -> ('t, 'c, 'a) t
(** [contramap f k] reads [k] from a larger context ['t], through [f]. The
    identity and metadata are unchanged: it is the same feature. Used to read
    domain features from a stateful policy's environment. *)

val contramap_snapshot : ('t -> 's) -> ('s, 'a) snapshot -> ('t, 'a) snapshot
val id : ('s, 'c, 'a) t -> Id.t
val name : ('s, 'c, 'a) t -> string
val measure : ('s, 'c, 'a) t -> Value.Measure.t
val get : ('s, 'c, 'a) t -> 's -> 'c -> 'a option
val snapshot_id : ('s, 'a) snapshot -> Id.t
val snapshot_name : ('s, 'a) snapshot -> string
val snapshot_measure : ('s, 'a) snapshot -> Value.Measure.t
val get_snapshot : ('s, 'a) snapshot -> 's -> 'a option
val ty : ('s, 'c, 'a) t -> 'a Value.ty
val snapshot_ty : ('s, 'a) snapshot -> 'a Value.ty

val instrument :
  (('s -> 'c -> 'a option) -> 's -> 'c -> 'a option) ->
  ('s, 'c, 'a) t ->
  ('s, 'c, 'a) t
(** [instrument f k] is [k] with its getter replaced by [f (get k)]: the same
    feature identity, observed. For debugging tools such as {!Audit}; a wrapper
    that changes values makes a different feature under the same name. *)

val instrument_snapshot :
  (('s -> 'a option) -> 's -> 'a option) ->
  ('s, 'a) snapshot ->
  ('s, 'a) snapshot
