(** Small, individually justified policy transformations.

    This is not an optimizing compiler. Each function implements one law of
    [docs/algebra-laws.md] and states its side condition, meaning what it
    preserves.

    {b Soundness for arbitrary getters} (ADR 0017). Every rewrite except
    {!fuse_filters} preserves the exact sequence of feature reads (same
    features, same candidates, same order), so it is sound whatever the getters
    do. {!fuse_filters} reorders reads and is applied only to features declared
    pure.

    What each rewrite preserves:

    - {b decision}: equal results on every input where both succeed.
    - {b success}: one succeeds iff the other does.
    - {b error}: the same first error.

    Every rewrite also applies inside the branches of [if_] and [both].

    The trace of a rewritten policy differs from the original's by design;
    traces are not part of the equivalence. *)

val fold_conditions : ('s, 'a, 'b) Policy.t -> ('s, 'a, 'b) Policy.t
(** [if_ true_ p q] becomes [p] and [if_ false_ p q] becomes [q]. Preserves
    decision, success and error (laws IF1, IF2): a literal condition reads
    nothing and cannot fail. *)

val right_associate : ('s, 'a, 'b) Policy.t -> ('s, 'a, 'b) Policy.t
(** [(p >>> q) >>> r] becomes [p >>> (q >>> r)], everywhere. Preserves decision,
    success and error (associativity, law A2). *)

val eliminate_id : ('s, 'a, 'b) Policy.t -> ('s, 'a, 'b) Policy.t
(** Removes [id] from compositions. Preserves decision, success and error
    (identity, law A1). *)

val drop_true_filters : ('s, 'a, 'b) Policy.t -> ('s, 'a, 'b) Policy.t
(** [filter true_] becomes [id]. Preserves decision, success and error (law F1):
    a literal [true] reads nothing and cannot fail. *)

val fuse_filters : ('s, 'a, 'b) Policy.t -> ('s, 'a, 'b) Policy.t
(** [filter p >>> filter q] becomes [filter (and_ p q)], on adjacent filters of
    a right-associated chain. Preserves decision and success, but {b not} error:
    the fused filter evaluates [p] and [q] candidate by candidate, while the
    original evaluates [p] on every candidate first, so the two can report
    different first errors (law F3; counterexample C4).

    Because it reorders feature reads, it applies only when every feature in [p]
    and [q] is classified {!Feature.Pure}; unknown effects block it (ADR 0017,
    counterexample C15). *)

val rank_take1_to_best : ('s, 'a, 'b) Policy.t -> ('s, 'a, 'b) Policy.t
(** [rank keys >>> take 1] becomes [best keys], on a right-associated chain.
    Preserves decision, success and error (law R1): both evaluate every key of
    every candidate in set order, and use the same total order. *)

(** The equivalence a combined rewrite must preserve ([docs/algebra-laws.md],
    "Equivalence"). *)
type preserve =
  | Exact  (** [≡]: decision, success and the first error. *)
  | Decision_and_success
      (** [≈s]: decision and success; the first error may differ. *)

val simplify :
  preserve:preserve -> ('s, 'a, 'b) Policy.t -> ('s, 'a, 'b) Policy.t
(** [fold_conditions], [right_associate], [drop_true_filters], [eliminate_id],
    [fuse_filters] (only with [~preserve:Decision_and_success]), then
    [rank_take1_to_best]. Every step preserves at least [≈s], which is a
    congruence, so the composition preserves [≈s]; with [~preserve:Exact] every
    step preserves [≡], so it preserves [≡]. The caller must choose: there is no
    default strength. *)
