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
