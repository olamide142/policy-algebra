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

(** {1 Dependency and effect classes}

    ADR 0017. Every feature carries a classification used by analyses that must
    be sound for arbitrary getters: which part of its context it may read, and
    whether evaluating it may have effects. The default is the conservative
    class: unknown effects, reads anything. *)

type purity =
  | Pure
      (** Declared by the adapter: the getter is a function of its arguments,
          with no effects. An external contract ({!Audit} can detect, not prove,
          a violation). *)
  | Unknown_effects
      (** The default: the getter may have effects or depend on hidden state.
          Rewrites that reorder or drop feature reads are blocked. *)

type outcome_field = Selected_count | Accepted | Output | Was_selected

type reads =
  | Anything  (** Anything reachable from its context. The default. *)
  | Domain
      (** Only the domain snapshot of a stateful environment ({!Env.lift}). *)
  | Memory of Cell.location  (** One memory location ({!Env.register}). *)
  | Outcome of outcome_field  (** One outcome field ({!Env}). *)

type dependency = { purity : purity; reads : reads }

val unknown : dependency
(** [{ purity = Unknown_effects; reads = Anything }]. *)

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
  ?purity:purity ->
  namespace:string ->
  name:string ->
  ty:'a Value.ty ->
  measure:Value.Measure.t ->
  ('s -> 'c -> 'a option) ->
  ('s, 'c, 'a) t

val snapshot :
  ?purity:purity ->
  namespace:string ->
  name:string ->
  ty:'a Value.ty ->
  measure:Value.Measure.t ->
  ('s -> 'a option) ->
  ('s, 'a) snapshot

val contramap : ('t -> 's) -> ('s, 'c, 'a) t -> ('t, 'c, 'a) t
(** [contramap f k] reads [k] from a larger context ['t], through [f]. The
    identity and metadata are unchanged. Because [f] is arbitrary, the result is
    classified {!unknown}; {!Env.lift} is the classified way to read domain
    features from a stateful environment. *)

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

val dependency : ('s, 'c, 'a) t -> dependency
val snapshot_dependency : ('s, 'a) snapshot -> dependency

(** Assert a classification. The library uses this for the features it builds
    ({!Env}). An adapter that uses it takes on the obligation that the
    classification is true: analyses and rewrites trust it. *)
module Unsafe : sig
  val classify : dependency -> ('s, 'c, 'a) t -> ('s, 'c, 'a) t
  val classify_snapshot : dependency -> ('s, 'a) snapshot -> ('s, 'a) snapshot
end
