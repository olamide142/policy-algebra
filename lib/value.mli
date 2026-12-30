(** Scalar value types and units of measure.

    The MVP supports two value types, [int64] and [bool]. The value type of an
    expression is enforced statically by the GADT in {!Expr}: a Boolean
    expression cannot be used where an integer is required. Units of measure are
    metadata checked dynamically by {!Check}; they are not part of the OCaml
    type. Units form a free abelian group over named base units (products and
    quotients, integer exponents), so [token/tick * tick = token]. There is no
    conversion between different base units, and no distinction between an
    instant and a duration (ADR 0007). *)

type _ ty = Int : int64 ty | Bool : bool ty

val ty_name : 'a ty -> string

module Measure : sig
  type t =
    | Unitless  (** A dimensionless score or ordinal, e.g. a priority. *)
    | Named of string
        (** A named base unit such as ["tick"] or ["memory_unit"]. *)
    | Product of (string * int) list
        (** A product of base units with integer exponents, e.g.
            [Product [ ("token", 1); ("tick", -1) ]] for tokens per tick.
            Usually built with {!mul}, {!div} or {!per}. *)

  val normalize : t -> (string * int) list
  (** The canonical form: base units sorted by name, exponents summed, zero
      exponents removed. [Unitless] is [[]]; [Named u] is [[(u, 1)]]. *)

  val equal : t -> t -> bool
  (** Equality of canonical forms: [Named "a"] equals [Product [ ("a", 1) ]],
      and [Product []] equals [Unitless]. *)

  val mul : t -> t -> t
  val div : t -> t -> t

  val per : t -> t -> t
  (** [per a b] is [div a b], for reading: [per token tick]. *)

  val to_string : t -> string
  (** E.g. ["unitless"], ["tick"], ["token/tick"], ["replica*cpu_milli"]. *)
end

val checked_add : int64 -> int64 -> int64 option
(** [checked_add a b] is [Some (a + b)], or [None] on signed 64-bit overflow. *)

val checked_sub : int64 -> int64 -> int64 option
(** [checked_sub a b] is [Some (a - b)], or [None] on signed 64-bit overflow. *)

val checked_mul : int64 -> int64 -> int64 option
(** [checked_mul a b] is [Some (a * b)], or [None] on signed 64-bit overflow. *)

val floor_div : int64 -> int64 -> int64 option
(** [floor_div a b] is [Some ⌊a / b⌋], rounding toward negative infinity. [None]
    if [b = 0] or the quotient overflows ([min_int / -1]). *)

val fnv1a : string -> int64
(** 64-bit FNV-1a hash of a string's bytes. *)

val splitmix64 : int64 -> int64
(** The SplitMix64 output for state [z]: the finalizer applied to
    [z + 0x9E3779B97F4A7C15]. *)

val uniform :
  seed:int64 ->
  stream:string ->
  candidate:string option ->
  bound:int64 ->
  int64 option
(** [uniform ~seed ~stream ~candidate ~bound] is a draw from 0 (inclusive) to
    [bound] (exclusive), a pure function of its arguments (ADR 0011). [None] iff
    [bound <= 0].

    Specification, so that other implementations can reproduce it bit for bit
    (all arithmetic modulo 2{^ 64}):
    - [h s] is 64-bit FNV-1a of the bytes of [s] (offset basis
      [0xcbf29ce484222325], prime [0x100000001b3]);
    - [mix z] is the SplitMix64 finalizer of [z + 0x9E3779B97F4A7C15];
    - the key is [mix (mix (seed lxor h stream) lxor c)], with [c = 0] for no
      candidate and [c = h ("c:" ^ id)] for candidate [id];
    - draw [i] is [x_i = mix (key + i)], for [i = 0, 1, ...];
    - with [t = 2{^64} mod bound], the result is [x_i mod bound] for the first
      [i] with [x_i >= t] (unsigned). Rejecting [x_i < t] makes every residue
      equally likely (no modulo bias). *)

val ceil_div : int64 -> int64 -> int64 option
(** [ceil_div a b] is [Some ⌈a / b⌉], rounding toward positive infinity. [None]
    under the same conditions as {!floor_div}. *)

(** {1 Exact rationals and fixed-point rescaling (ADR 0022)} *)

type rounding = Wide.rounding =
  | Floor  (** toward negative infinity *)
  | Ceil  (** toward positive infinity *)
  | Half_even  (** to nearest; an exact half goes to the even neighbour *)

val rounding_to_string : rounding -> string

val mul_div : rounding -> int64 -> int64 -> int64 -> int64 option
(** [mul_div r a b c] is [a * b / c] rounded as [r], computed {e exactly}: the
    product [a * b] is formed in 128 bits, so it cannot overflow, and the result
    is [None] only if [c = 0] or the rounded quotient does not fit in 64 bits.
    This is the fixed-point rescaling primitive: with a scale of [1000],
    [mul_div r x k 1000] multiplies the fixed-point values [x] and [k / 1000].
*)

(** Exact rational numbers with 64-bit numerator and denominator.

    A value is always in lowest terms with a positive denominator, so equal
    rationals have equal representations. Every operation computes its result
    exactly in wide arithmetic ({!Wide}) and reduces it; the result is [None]
    only when the {e reduced} result does not fit, never because an intermediate
    product was large. Comparison is exact and cannot fail. *)
module Q : sig
  type t

  val num : t -> int64

  val den : t -> int64
  (** The numerator and the (positive) denominator, in lowest terms. *)

  val of_int : int64 -> t
  val zero : t
  val one : t

  val make : int64 -> int64 -> t option
  (** [make n d] is [n / d] in lowest terms. [None] if [d = 0], or if the
      reduced fraction does not fit: its denominator or numerator is [2{^63}],
      as in [make 1 min_int] (denominator [2{^63}] after the sign moves to the
      numerator). *)

  val compare : t -> t -> int
  (** The numeric order, exactly. Total, and never fails. *)

  val equal : t -> t -> bool
  val add : t -> t -> t option
  val sub : t -> t -> t option
  val mul : t -> t -> t option

  val div : t -> t -> t option
  (** [None] if the divisor is zero or the result does not fit. *)

  val min : t -> t -> t
  val max : t -> t -> t

  val round : rounding -> t -> int64
  (** The rational rounded to an integer. Never fails: the result lies between 0
      and the numerator. *)

  val to_string : t -> string
  (** ["n"] when the denominator is 1, otherwise ["n/d"]. *)
end
