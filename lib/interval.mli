(** The interval abstract domain over the integers (ADR 0023).

    An interval is either {!bot}, the empty set ("unreachable": no value can
    occur), or a closed range [[lo, hi]] of mathematical integers with exact
    {!Wide} endpoints. "Unknown" is not a separate element: an unknown 64-bit
    value is the range {!int64_range}, which {!to_string} prints as
    ["any int64"].

    Endpoints may lie outside the 64-bit range: the exact result of [a + b] or
    [a * b] for 64-bit [a], [b] is an interval of mathematical integers, and the
    analysis compares it with the 64-bit range to decide whether the operation
    can overflow.

    {b Concretization.} [γ(bot) = ∅] and [γ([lo, hi]) = {x ∈ ℤ | lo ≤ x ≤ hi}].
    Every transfer function [f#] below is {e sound}: for [x ∈ γ(a)] and
    [y ∈ γ(b)], the exact mathematical [f(x, y)] lies in [γ(f#(a, b))]
    (docs/analysis.md §3 states and proves each one).

    {b Preconditions.} Inputs of {!add}, {!sub}, {!mul}, {!div} and {!neg} have
    endpoints of magnitude at most [2{^63}] (true of every 64-bit range); for
    {!div} the dividend may be a {!mul} result. This keeps every endpoint
    computation within {!Wide}'s exact range. *)

type t = private
  | Bot
  | I of Wide.t * Wide.t  (** [I (lo, hi)] with [lo <= hi]. *)

val bot : t

val int64_range : t
(** [[-2{^63}, 2{^63} - 1]]: any 64-bit value. *)

val point : int64 -> t

val range : int64 -> int64 -> t
(** [range lo hi], or {!bot} if [lo > hi]. *)

val of_wide : Wide.t -> Wide.t -> t
val is_bot : t -> bool
val equal : t -> t -> bool
val mem : Wide.t -> t -> bool
val subset : t -> t -> bool

val join : t -> t -> t
(** The smallest interval containing both (the hull). *)

val meet : t -> t -> t

val within_int64 : t -> bool
(** Every value fits in 64 bits ([bot] does, vacuously). *)

val outside_int64 : t -> bool
(** Not [bot], and no value fits in 64 bits. *)

val clip64 : t -> t
(** [meet t int64_range]: the values that survive a 64-bit overflow check. *)

val contains_zero : t -> bool
val is_point_zero : t -> bool
val lower : t -> Wide.t option
val upper : t -> Wide.t option

val at_most : Wide.t -> t
(** [[-2{^127} + 1, x]] (practically unbounded below), for refinement. *)

val at_least : Wide.t -> t
val add : t -> t -> t
val sub : t -> t -> t
val neg : t -> t
val mul : t -> t -> t
val min_ : t -> t -> t
val max_ : t -> t -> t

val div : Wide.rounding -> t -> t -> t
(** [div r a b] contains [r(x / y)] for every [x ∈ a] and nonzero [y ∈ b];
    {!bot} if [b ⊆ {0}]. Whether [0 ∈ b] (a division by zero) is a separate
    question ({!contains_zero}). *)

val magnitude : t -> Wide.t option
(** [max |x|] over the interval; [None] for {!bot}. *)

val signed_width : t -> int option
(** The smallest [w] such that every value fits in [w]-bit two's complement;
    [None] for {!bot}. *)

val to_string : t -> string
(** ["unreachable"], ["any int64"], ["{n}"] or ["[lo, hi]"]. *)
