(** Exact signed integers of up to 127 bits of magnitude, for intermediate
    results of 64-bit arithmetic (ADR 0022).

    This module is a building block of {!Value.Q} and {!Value.mul_div}: it lets
    them compute [a * b] and [a * d - c * b] for 64-bit operands exactly, and
    fail only if the {e final} result does not fit in 64 bits. Nothing here can
    overflow on such inputs: a product of two 64-bit integers has magnitude at
    most [2{^126}], and a sum of two such products at most [2{^127}] in
    magnitude, which the representation holds.

    The representation is sign and magnitude, the magnitude being an unsigned
    128-bit integer stored in two 64-bit words. Operations whose magnitudes
    would reach [2{^127}] or more are outside this module's contract; the
    functions that could produce one say so. *)

type t

type rounding =
  | Floor  (** toward negative infinity *)
  | Ceil  (** toward positive infinity *)
  | Half_even
      (** to the nearest integer; an exact half goes to the even neighbour
          (banker's rounding, unbiased on average) *)

val zero : t
val of_int64 : int64 -> t

val to_int64 : t -> int64 option
(** [None] if the value is outside [[-2{^63}, 2{^63} - 1]]. *)

val mul64 : int64 -> int64 -> t
(** The exact product of two 64-bit integers. Never fails. *)

val add : t -> t -> t
(** Exact sum. Contract: the operands' magnitudes add up to less than [2{^127}],
    which holds for sums of two {!mul64} results. *)

val neg : t -> t
val sub : t -> t -> t
val sign : t -> int

val compare : t -> t -> int
(** The usual total order on integers. *)

val equal : t -> t -> bool

val gcd : t -> t -> t
(** The greatest common divisor of the magnitudes, non-negative. [gcd 0 0 = 0].
*)

val div_exact : t -> t -> t
(** [div_exact a b] is [a / b] when [b] divides [a] and [b <> 0]. Raises
    [Invalid_argument] if [b = 0]; the result is unspecified if [b] does not
    divide [a]. *)

val div_round : rounding -> t -> t -> t
(** [div_round r a b] is [a / b] rounded as [r], exactly. Raises
    [Invalid_argument] if [b = 0]. *)

val to_string : t -> string
(** Decimal. *)

val one : t
val succ : t -> t
val pred : t -> t
val min : t -> t -> t
val max : t -> t -> t

val signed_width : t -> int
(** The smallest [w >= 1] such that the value is representable in [w]-bit two's
    complement: [-2{^(w-1)} <= x <= 2{^(w-1)} - 1]. [signed_width 0 = 1],
    [signed_width (-1) = 1], [signed_width 1 = 2], and [signed_width] of
    [min_int] is 64. Used by the bit-width analysis (ADR 0023). *)
