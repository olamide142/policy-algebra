(** Structured identities of memory locations (ADR 0016).

    A {e schema} is a generative namespace for memory declarations: two calls to
    {!fresh_schema} give distinct schemas, even with the same name. A
    {e location} is a register or a whole table, identified by its schema, its
    kind and its name. A {e cell} is a register or one entry of a table.
    Identities are compared structurally on (schema, kind, name, key), never by
    formatting them as strings, so a register named ["t[x]"] and entry [x] of
    table [t] are different cells. *)

type schema = private { uid : int; name : string }
type kind = Register | Table
type location = private { schema : schema; kind : kind; name : string }

type t = private
  | Register_cell of location
  | Entry of location * string  (** A table location and a candidate key. *)

val fresh_schema : string -> schema
(** A new schema, distinct from every other. Its [name] is for printing; the
    checks of {!Stateful.check} reject two distinct schemas with one name in one
    policy, so printed identities are unambiguous there. *)

val location : schema -> kind -> string -> location

val register : location -> t
(** The cell of a register location. *)

val entry : location -> string -> t
(** Entry [key] of a table location. *)

val location_of : t -> location
val equal_schema : schema -> schema -> bool
val equal_location : location -> location -> bool
val compare_location : location -> location -> int
val equal : t -> t -> bool
val compare : t -> t -> int

val location_to_string : location -> string
(** ["schema.name"]; a table is shown as ["schema.name[]"]. *)

val to_string : t -> string
(** ["schema.name"] or ["schema.table[key]"]. For display only: identity is
    never decided by comparing these strings. *)

(** {1 Footprints}

    A static over-approximation of the memory locations a part of a policy may
    read or write. [Unbounded] is the conservative value for parts whose
    dependencies are unknown (an arbitrary getter over the environment). *)

type footprint = Within of location list | Unbounded

val empty : footprint
val union : footprint -> footprint -> footprint

val within : location list -> footprint
(** Sorted and deduplicated. *)

val disjoint : footprint -> footprint -> bool
(** [false] if either is [Unbounded]. *)

val footprint_to_string : footprint -> string
