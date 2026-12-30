(** Typed, symbolic decision policies.

    [('s, 'a, 'b) t] maps an input of type ['a] to an output of type ['b] under
    snapshot ['s]. The collection types in the indices make ill-shaped
    compositions fail to type-check: [take 1 >>> rank [...]] is rejected because
    {!take} produces a {!Selection.t} and {!rank} consumes a {!Candidate_set.t}.

    Building a policy evaluates nothing. Shape compatibility is static;
    parameter validity (non-negative counts, units, feature metadata) is checked
    by {!Check} before evaluation. The type is [private]: inspect by pattern
    matching, build with the functions below. *)

type direction = Ranked.direction = Asc | Desc

type ('s, 'c) key = private {
  direction : direction;
  expr : ('s, 'c, Value.Q.t) Expr.t;
      (** Keys are compared as exact rationals; an integer key [e] is stored as
          [Expr.Rat.of_int e] (ADR 0022). *)
}

(** Which candidates of a collection an aggregate ranges over: every candidate
    of a set or ranking, the selected ones of a selection, the packed ones of an
    allocation or a multi-resource packing (in ranking order). The witness also
    tells the type checker the collection's candidate type. *)
type (_, _) members =
  | Of_set : ('c Candidate_set.t, 'c) members
  | Of_ranked : ('c Ranked.t, 'c) members
  | Of_selection : ('c Selection.t, 'c) members
  | Of_allocation : ('c Allocation.t, 'c) members
  | Of_packing : ('c Packing.t, 'c) members

(** An aggregate of the members (ADR 0010). [Min_or] and [Max_or] give their
    context expression for an empty collection. *)
type ('s, 'c) aggregate =
  | Count
  | Sum of ('s, 'c, int64) Expr.t
  | Min_or of ('s, 'c, int64) Expr.t * ('s, int64) Expr.ctx
  | Max_or of ('s, 'c, int64) Expr.t * ('s, int64) Expr.ctx

type ('s, 'c) resource = private {
  resource : string;
  demand : ('s, 'c, int64) Expr.t;  (** Each candidate's cost. *)
  limit : ('s, int64) Expr.ctx;  (** The budget. *)
}
(** One resource of a multi-resource packing ({!pack}). *)

type ('s, 'a, 'b) t = private
  | Id : ('s, 'a, 'a) t
  | Then : ('s, 'a, 'b) t * ('s, 'b, 'c) t -> ('s, 'a, 'c) t
  | Filter :
      ('s, 'c, bool) Expr.t
      -> ('s, 'c Candidate_set.t, 'c Candidate_set.t) t
  | Rank : ('s, 'c) key list -> ('s, 'c Candidate_set.t, 'c Ranked.t) t
  | Take : int -> ('s, 'c Ranked.t, 'c Selection.t) t
  | Best : ('s, 'c) key list -> ('s, 'c Candidate_set.t, 'c Selection.t) t
  | Greedy_pack : {
      cost : ('s, 'c, int64) Expr.t;
      budget : ('s, int64) Expr.ctx;
    }
      -> ('s, 'c Ranked.t, 'c Allocation.t) t
  | Pack : ('s, 'c) resource list -> ('s, 'c Ranked.t, 'c Packing.t) t
  | If : ('s, bool) Expr.ctx * ('s, 'a, 'b) t * ('s, 'a, 'b) t -> ('s, 'a, 'b) t
  | Both : ('s, 'a, 'b) t * ('s, 'a, 'c) t -> ('s, 'a, 'b * 'c) t
  | Fst : ('s, 'a * 'b, 'a) t
  | Snd : ('s, 'a * 'b, 'b) t
  | Guard :
      ('s, 'c, bool) Expr.t
      -> ('s, 'c Selection.t, 'c Selection.t Verdict.t) t
  | Accept : ('s, 'a, 'a Verdict.t) t
  | Reject : string -> ('s, 'a, 'b Verdict.t) t
  | Compute : ('s, int64) Expr.ctx -> ('s, 'a, int64) t
  | Aggregate : ('a, 'c) members * ('s, 'c) aggregate -> ('s, 'a, int64) t
  | Require :
      ('a, 'c) members * ('s, 'c) aggregate * Expr.cmp * ('s, int64) Expr.ctx
      -> ('s, 'a, 'a Verdict.t) t

val id : ('s, 'a, 'a) t

val then_ : ('s, 'a, 'b) t -> ('s, 'b, 'c) t -> ('s, 'a, 'c) t
(** Left-to-right composition: evaluate the first, feed its result to the
    second. An error in the first stops evaluation. *)

val ( >>> ) : ('s, 'a, 'b) t -> ('s, 'b, 'c) t -> ('s, 'a, 'c) t
(** [( >>> ) = then_]. *)

val filter :
  ('s, 'c, bool) Expr.t -> ('s, 'c Candidate_set.t, 'c Candidate_set.t) t

val asc : ('s, 'c, int64) Expr.t -> ('s, 'c) key
val desc : ('s, 'c, int64) Expr.t -> ('s, 'c) key

val asc_rat : ('s, 'c, Value.Q.t) Expr.t -> ('s, 'c) key
(** A key over an exact rational, such as a share [used / capacity]. Ratios are
    compared exactly (ADR 0022), so two shares that are equal as fractions tie,
    and unequal ones never tie because of rounding. *)

val desc_rat : ('s, 'c, Value.Q.t) Expr.t -> ('s, 'c) key

val rank : ('s, 'c) key list -> ('s, 'c Candidate_set.t, 'c Ranked.t) t
(** Keys are compared lexicographically; identity ascending is the final,
    implicit tie-break. [rank []] orders by identity. *)

val take : int -> ('s, 'c Ranked.t, 'c Selection.t) t
val first : ('s, 'c Ranked.t, 'c Selection.t) t

val best : ('s, 'c) key list -> ('s, 'c Candidate_set.t, 'c Selection.t) t
(** [best keys] decides exactly as [rank keys >>> take 1], including which error
    is reported, but by a linear scan without sorting. It is the target of
    {!Rewrite.rank_take1_to_best}; the named policies use the reference form
    [rank >>> take 1]. *)

val greedy_pack :
  cost:('s, 'c, int64) Expr.t ->
  budget:('s, int64) Expr.ctx ->
  ('s, 'c Ranked.t, 'c Allocation.t) t
(** The budget is a context expression, evaluated once per evaluation. *)

val resource :
  string ->
  cost:('s, 'c, int64) Expr.t ->
  budget:('s, int64) Expr.ctx ->
  ('s, 'c) resource

val pack : ('s, 'c) resource list -> ('s, 'c Ranked.t, 'c Packing.t) t
(** [pack [resource "cpu" ~cost ~budget; ...]]: multi-resource greedy packing
    ({!Packing.pack}). Scans the ranking and accepts each candidate that fits
    every resource. Each budget is evaluated once, in resource order; then each
    candidate's costs, in resource order. A one-resource [pack] selects what
    {!greedy_pack} selects. Resource names must be distinct and the list
    nonempty ({!Check}). *)

(** {1 Conditional} *)

val if_ :
  ('s, bool) Expr.ctx -> ('s, 'a, 'b) t -> ('s, 'a, 'b) t -> ('s, 'a, 'b) t
(** [if_ c p q] evaluates the context predicate [c] once, against the snapshot,
    then runs [p] if it is true and [q] otherwise. Only the chosen branch runs.
    Both branches have the same input and output types. *)

(** {1 Product} *)

val both : ('s, 'a, 'b) t -> ('s, 'a, 'c) t -> ('s, 'a, 'b * 'c) t
(** [both p q] runs [p], then [q], on the same input and pairs the results. It
    is sequential and pure; it causes no simultaneous effects. An error in [p]
    means [q] is not run. *)

val fst_ : ('s, 'a * 'b, 'a) t
val snd_ : ('s, 'a * 'b, 'b) t

val partition :
  ('s, 'c, bool) Expr.t ->
  ('s, 'c Candidate_set.t, 'c Candidate_set.t * 'c Candidate_set.t) t
(** [partition p] is [both (filter p) (filter (not_ p))]: the candidates that
    satisfy [p] and those that do not, each in input order. Together they
    contain every input candidate exactly once. *)

(** {1 Verdicts} *)

val guard :
  ('s, 'c, bool) Expr.t -> ('s, 'c Selection.t, 'c Selection.t Verdict.t) t
(** [guard p] checks every selected candidate against [p]. If all satisfy it,
    the selection is [Accepted] unchanged; otherwise it is [Rejected], listing
    the violating candidates. A guard never searches for an alternative:
    [rank ks >>> take 1 >>> guard p] can reject where
    [filter p >>> rank ks >>> take 1] finds another candidate. *)

val accept : ('s, 'a, 'a Verdict.t) t
(** Wrap any result as [Accepted]. *)

val reject : string -> ('s, 'a, 'b Verdict.t) t
(** A deliberate refusal to decide, with a reason. It ignores its input. *)

val compute : ('s, int64) Expr.ctx -> ('s, 'a, int64) t
(** A numeric decision (ADR 0009): evaluate a context expression, from the
    snapshot (and, in a stateful policy, memory), ignoring the input. Used for
    decisions that are quantities rather than selections, such as a controller's
    output or a replica count. Its unit is the expression's. *)

(** {1 Aggregates}

    ADR 0010. Evaluated over the members in collection order, stopping at the
    first error. [sum] is checked (overflow is {!Error.Overflow}). [count] is
    unitless; the others have the expression's unit. *)

val count : ('a, 'c) members -> ('s, 'a, int64) t
val sum : ('a, 'c) members -> ('s, 'c, int64) Expr.t -> ('s, 'a, int64) t

val min_of :
  ('a, 'c) members ->
  ('s, 'c, int64) Expr.t ->
  if_empty:('s, int64) Expr.ctx ->
  ('s, 'a, int64) t

val max_of :
  ('a, 'c) members ->
  ('s, 'c, int64) Expr.t ->
  if_empty:('s, int64) Expr.ctx ->
  ('s, 'a, int64) t

val require :
  ('a, 'c) members ->
  ('s, 'c) aggregate ->
  Expr.cmp ->
  ('s, int64) Expr.ctx ->
  ('s, 'a, 'a Verdict.t) t
(** An aggregate guard: [require m agg op k] accepts its input unchanged iff
    [agg op k] holds, and otherwise rejects it with no violations. E.g.
    [require Of_selection Count Ge (Expr.int 3L)]: "at least 3 selected". *)

val map_features : ('s, 'u) Expr.feature_map -> ('s, 'a, 'b) t -> ('u, 'a, 'b) t
(** [p] with every feature replaced through the map ({!Expr.map_features}).
    {!Stateful.of_pure} uses it with {!Env.lift}, which keeps each feature's
    classification. *)

val map_snapshot : ('u -> 's) -> ('s, 'a, 'b) t -> ('u, 'a, 'b) t
(** [map_snapshot f p] is [p] with every expression reading its snapshot through
    [f] ({!Expr.map_snapshot}); its features are classified {!Feature.unknown}.
    Evaluating it on [u] is evaluating [p] on [f u]. Used to embed a pure policy
    in a stateful environment ({!Stateful.of_pure}). *)
