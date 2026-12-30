(** Typed expressions.

    [('s, 'c, 'a) t] evaluates to an ['a] for snapshot ['s] and candidate ['c].

    {b Context expressions.} [('s, 'a) ctx] is [('s, scope, 'a) t]: the same
    language, with the candidate type fixed to the abstract type {!scope}. A
    {!Feature.t} declared for some candidate type ['c] cannot be used where
    [scope] is required, so a context expression cannot read a candidate; it may
    read snapshot features ({!snapshot}) and literals, and use every operator.
    Context expressions are used where a value must be the same for all
    candidates: a packing budget, a conditional's test, a proposal's version.
    {!ctx} lifts one into a candidate expression.

    {b Types and units.} The value type ['a] is checked by OCaml. Units are
    checked by {!Check} (ADR 0007):
    - the operands of a comparison, [add], [sub], [min_] and [max_] must have
      equal units, and the result carries that unit; an integer literal has no
      unit of its own and adopts its partner's;
    - [mul] multiplies units and the division operators divide them, so
      [elapsed * rate] has unit [tick * token/tick = token]; here a literal is a
      dimensionless scalar.

    There is no distinction between instants and durations: [deadline - now] has
    unit ["tick"].

    {b Evaluation.} Left operand before right. [and_] and [or_] short-circuit,
    so [and_ false_ e] never evaluates [e] and never reports its errors. [add],
    [sub], [mul] and the divisions are checked: signed 64-bit overflow is
    {!Error.Overflow}, never wraparound, and a zero divisor is
    {!Error.Division_by_zero}. Division rounds as named ([div_floor] toward
    negative infinity, [div_ceil] toward positive infinity); there is no
    truncating division. [min_] and [max_] cannot fail.

    The type is [private]: inspect it by pattern matching, build it with the
    functions below. *)

type cmp = Lt | Le | Eq | Ge | Gt
type arith = Add | Sub | Min | Max | Mul | Div_floor | Div_ceil
type rat_op = Radd | Rsub | Rmul | Rdiv | Rmin | Rmax
type rounding = Value.rounding = Floor | Ceil | Half_even

type scope
(** The candidate type of context expressions. It has no public values. *)

type ('s, 'c, 'a) t = private
  | Int : int64 -> ('s, 'c, int64) t
  | Bool : bool -> ('s, 'c, bool) t
  | Field : ('s, 'c, 'a) Feature.t -> ('s, 'c, 'a) t
  | Snapshot : ('s, 'a) Feature.snapshot -> ('s, 'c, 'a) t
  | Ctx : ('s, scope, 'a) t -> ('s, 'c, 'a) t
  | Arith : arith * ('s, 'c, int64) t * ('s, 'c, int64) t -> ('s, 'c, int64) t
  | Cmp : cmp * ('s, 'c, int64) t * ('s, 'c, int64) t -> ('s, 'c, bool) t
  | And : ('s, 'c, bool) t * ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Or : ('s, 'c, bool) t * ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Not : ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Uniform : {
      seed : ('s, scope, int64) t;
      stream : string;
      bound : ('s, 'c, int64) t;
    }
      -> ('s, 'c, int64) t
  | Of_int : ('s, 'c, int64) t -> ('s, 'c, Value.Q.t) t
  | Rat_arith :
      rat_op * ('s, 'c, Value.Q.t) t * ('s, 'c, Value.Q.t) t
      -> ('s, 'c, Value.Q.t) t
  | Rat_cmp :
      cmp * ('s, 'c, Value.Q.t) t * ('s, 'c, Value.Q.t) t
      -> ('s, 'c, bool) t
  | Round : rounding * ('s, 'c, Value.Q.t) t -> ('s, 'c, int64) t
  | Mul_div :
      rounding * ('s, 'c, int64) t * ('s, 'c, int64) t * ('s, 'c, int64) t
      -> ('s, 'c, int64) t

type ('s, 'a) ctx = ('s, scope, 'a) t

(** {1 Leaves} *)

val int : int64 -> ('s, 'c, int64) t
val bool : bool -> ('s, 'c, bool) t
val true_ : ('s, 'c, bool) t
val false_ : ('s, 'c, bool) t
val field : ('s, 'c, 'a) Feature.t -> ('s, 'c, 'a) t

val snapshot : ('s, 'a) Feature.snapshot -> ('s, 'c, 'a) t
(** Read a snapshot feature. Usable in candidate and context expressions. *)

val ctx : ('s, 'a) ctx -> ('s, 'c, 'a) t
(** Use a context expression inside a candidate expression. *)

val ctx_int : int64 -> ('s, int64) ctx
(** [ctx_int n] is [int n] at context type. *)

val ctx_field : ('s, 'a) Feature.snapshot -> ('s, 'a) ctx
(** [ctx_field f] is [snapshot f] at context type. *)

(** {1 Arithmetic (checked)} *)

val arith : arith -> ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, int64) t
val add : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, int64) t
val sub : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, int64) t
val min_ : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, int64) t
val max_ : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, int64) t
val mul : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, int64) t

val uniform :
  seed:('s, int64) ctx ->
  stream:string ->
  ('s, 'c, int64) t ->
  ('s, 'c, int64) t
(** [uniform ~seed ~stream bound] is a uniform draw from 0 (inclusive) to
    [bound] (exclusive) (ADR 0011): a pure function of the seed's value, the
    stream name, the candidate's identity (in a candidate expression) and the
    bound, specified by {!Value.uniform}. The seed is a context expression, so
    the caller supplies randomness explicitly (README ξ); evaluating with the
    same seed gives the same draw. Different streams, and different candidates
    within one stream, use different keys; they are independent only in the
    ideal model of ADR 0019, not for adversarially chosen seeds. A bound [<= 0]
    is {!Error.Invalid_bound}. The result has the bound's unit. *)

val div_floor : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, int64) t
(** [div_floor a b] is [⌊a / b⌋]. *)

val div_ceil : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, int64) t
(** [div_ceil a b] is [⌈a / b⌉]. *)

val mul_div :
  rounding:rounding ->
  ('s, 'c, int64) t ->
  ('s, 'c, int64) t ->
  ('s, 'c, int64) t ->
  ('s, 'c, int64) t
(** [mul_div ~rounding a b c] is [a * b / c], rounded as named, computed exactly
    with a 128-bit intermediate ({!Value.mul_div}, ADR 0022): it fails only if
    [c = 0] ({!Error.Division_by_zero}) or the rounded result does not fit
    ({!Error.Overflow}), never because [a * b] alone is large. Its unit is
    [unit a * unit b / unit c]. This is the fixed-point rescaling primitive:
    [mul_div ~rounding:Half_even x gain_milli (int 1000L)]. *)

(** {1 Exact rationals (ADR 0022)}

    Rational expressions have type [('s, 'c, Value.Q.t) t]. They are built from
    integer expressions with {!Rat.of_int} and {!Rat.ratio}, combined exactly,
    compared exactly, and turned back into integers only by an explicit
    {!Rat.round}. Units follow the integer rules: [ratio a b] has unit
    [unit a / unit b], and the additive operators and comparisons require equal
    units. Operands are evaluated left to right; a zero divisor is
    {!Error.Division_by_zero}, and a result whose lowest-terms numerator or
    denominator does not fit in 64 bits is {!Error.Overflow}. Comparisons never
    fail. *)
module Rat : sig
  val of_int : ('s, 'c, int64) t -> ('s, 'c, Value.Q.t) t

  val ratio : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, Value.Q.t) t
  (** [ratio a b] is the exact rational [a / b]. *)

  val arith :
    rat_op ->
    ('s, 'c, Value.Q.t) t ->
    ('s, 'c, Value.Q.t) t ->
    ('s, 'c, Value.Q.t) t

  val add :
    ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t

  val sub :
    ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t

  val mul :
    ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t

  val div :
    ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t

  val min_ :
    ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t

  val max_ :
    ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t

  val cmp :
    cmp -> ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, bool) t

  val lt : ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, bool) t
  val le : ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, bool) t
  val eq : ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, bool) t
  val ge : ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, bool) t
  val gt : ('s, 'c, Value.Q.t) t -> ('s, 'c, Value.Q.t) t -> ('s, 'c, bool) t

  val round : rounding:rounding -> ('s, 'c, Value.Q.t) t -> ('s, 'c, int64) t
  (** The rational rounded to an integer, as named. Never fails. *)
end

(** {1 Comparisons and logic} *)

val cmp : cmp -> ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val lt : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val le : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val eq : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val ge : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val gt : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t

val in_range :
  lo:('s, 'c, int64) t ->
  hi:('s, 'c, int64) t ->
  ('s, 'c, int64) t ->
  ('s, 'c, bool) t
(** [in_range ~lo ~hi x] is [and_ (le lo x) (le x hi)]. *)

val and_ : ('s, 'c, bool) t -> ('s, 'c, bool) t -> ('s, 'c, bool) t
val or_ : ('s, 'c, bool) t -> ('s, 'c, bool) t -> ('s, 'c, bool) t
val not_ : ('s, 'c, bool) t -> ('s, 'c, bool) t

(** {1 Inspection} *)

val measure : ('s, 'c, 'a) t -> Value.Measure.t option
(** The declared unit of an integer expression: a field's unit; for additive
    operators, the unit of the first operand that has one; for [mul] and the
    divisions, the product or quotient of the operands' units (a literal counts
    as dimensionless). [None] for literals, Boolean expressions, and arithmetic
    over literals only. *)

val arith_to_string : arith -> string
val rat_op_to_string : rat_op -> string
val cmp_to_string : cmp -> string

val compare_with : cmp -> int64 -> int64 -> bool
(** [compare_with op x y] is [x op y], by [Int64.compare]. *)

val to_string : ('s, 'c, 'a) t -> string

val dependencies : ('s, 'c, 'a) t -> (Feature.Id.t * Feature.dependency) list
(** Every feature read, with its dependency class, in evaluation order and with
    repetitions (ADR 0017). *)

val features : ('s, 'c, 'a) t -> Feature.Id.t list
(** Every feature read, in evaluation order, with repetitions. *)

val streams : ('s, 'c, 'a) t -> string list
(** The random streams drawn from ({!uniform}), with repetitions. *)

type ('s, 'u) feature_map = {
  candidate : 'c 'a. ('s, 'c, 'a) Feature.t -> ('u, 'c, 'a) Feature.t;
  snapshot : 'a. ('s, 'a) Feature.snapshot -> ('u, 'a) Feature.snapshot;
}
(** A way to read every feature from another context. *)

val map_features : ('s, 'u) feature_map -> ('s, 'c, 'a) t -> ('u, 'c, 'a) t
(** [e] with every feature replaced through the map; the structure is unchanged.
*)

val map_snapshot : ('t -> 's) -> ('s, 'c, 'a) t -> ('t, 'c, 'a) t
(** [map_snapshot f e] reads every feature of [e] from a larger context ['t]
    through [f] ({!Feature.contramap}); identities, units and structure are
    unchanged, and [eval (f t) e = eval t (map_snapshot f e)]. Because [f] is
    arbitrary, the features are classified {!Feature.unknown}; use
    {!map_features} with {!Env.lift} to keep classifications. *)

(** {1 Evaluation} *)

val eval : 's -> id:string -> 'c -> ('s, 'c, 'a) t -> ('a, Error.t) result
(** [eval s ~id c e] evaluates [e] for candidate [c], whose identity [id] is
    used only in error reports. *)

val eval_ctx : 's -> ('s, 'a) ctx -> ('a, Error.t) result
(** Evaluate a context expression against the snapshot alone. *)

type ('s, 'c) lookup = {
  field : 'a. ('s, 'c, 'a) Feature.t -> 'a option;
  snapshot : 'a. ('s, 'a) Feature.snapshot -> 'a option;
  scope_field : 'a. ('s, scope, 'a) Feature.t -> 'a option;
}
(** Where an evaluation reads feature values from. [None] is a missing value. *)

val eval_with :
  ('s, 'c) lookup -> id:string option -> ('s, 'c, 'a) t -> ('a, Error.t) result
(** [eval_with look ~id e] evaluates [e] reading every feature through [look];
    [id] is the candidate identity used in error reports and random draws.
    {!eval} is [eval_with] over the features' getters, so both share one
    semantics. The range analysis ({!Analysis}) uses it to check counterexamples
    given as values of feature identities (ADR 0023). *)
