(** Scalar value types and units of measure.

    The MVP supports two value types, [int64] and [bool]. The value type of an
    expression is enforced statically by the GADT in {!Expr}: a Boolean
    expression cannot be used where an integer is required. Units of measure are
    metadata checked dynamically by {!Check}; they are not part of the OCaml
    type, and dimensional typing is {b not} complete (there is no unit
    arithmetic or conversion). *)

type _ ty = Int : int64 ty | Bool : bool ty

val ty_name : 'a ty -> string

module Measure : sig
  type t =
    | Unitless  (** A dimensionless score or ordinal, e.g. a priority. *)
    | Named of string
        (** A named unit such as ["tick"] or ["memory_unit"]. Two named units
            are compatible only if their names are equal. *)

  val equal : t -> t -> bool
  val to_string : t -> string
end

val checked_add : int64 -> int64 -> int64 option
(** [checked_add a b] is [Some (a + b)], or [None] on signed 64-bit overflow. *)

val checked_sub : int64 -> int64 -> int64 option
(** [checked_sub a b] is [Some (a - b)], or [None] on signed 64-bit overflow. *)
