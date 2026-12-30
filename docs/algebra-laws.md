# Algebra laws (v0.1)

Laws of the algebra implemented in `lib/`: `Id`, `Then` (`>>>`), `Filter`, `Rank`, `Take`, `Best`, `Greedy_pack`, `If`, `Both`/`Fst`/`Snd`, `Guard`/`Accept`/`Reject`, over the expression language of `lib/expr.mli`. Semantics are in [semantics.md](semantics.md).

Property tests are **evidence, not proof**. Each law below has a proof sketch against the reference semantics and, where it matters, a test name in `test/law_properties.ml` and `test/operator_laws.ml` (laws), `test/properties.ml` (primitive properties) or `test/counterexamples.ml` (non-laws).

## Equivalence

Write `⟦P⟧(s, X)` for the result of evaluating checked policy `P` on snapshot `s` and input `X`: either `Ok y` or `Err e`, where `e` is the first error. Three increasingly strong relations are used:

| Relation | `P ≈ Q` means, for all valid `s, X` | Written |
|---|---|---|
| Decision | if both are `Ok`, the values are equal | `≈d` |
| Decision + success | `≈d`, and `P` is `Ok` iff `Q` is `Ok` | `≈s` |
| Exact | `⟦P⟧(s,X) = ⟦Q⟧(s,X)`, including the error | `≡` |

"Equal values" means the observable output of [semantics.md](semantics.md): ordered IDs, plus `used`/`remaining` for allocations. Traces are never part of the equivalence.

**Standing assumption (purity).** Feature getters are deterministic functions of `(s, candidate)` or `s`. All laws that re-evaluate or skip an expression depend on it. It is a contract on adapters, not something the library can check.

A predicate is **total** on `(s, X)` if it evaluates without error for every candidate of `X`.

## Laws

| # | Law | Relation | Conditions | Tests |
|---|---|---|---|---|
| A1 | `id >>> P ≡ P ≡ P >>> id` | ≡ | none | `14b`, `composition/identity` |
| A2 | `(P >>> Q) >>> R ≡ P >>> (Q >>> R)` | ≡ | none | `14a` |
| F1 | `filter true_ ≡ id` | ≡ | none | `F1` |
| F2 | `filter false_` returns the empty set | ≡ | none | `F2` |
| F3 | `filter p >>> filter q ≈s filter (p && q)` | ≈s | purity | `F3` (partial), `6` (total, ≡) |
| F3' | as F3, exact | ≡ | `p`, `q` total | `6` |
| F4 | `filter p >>> filter q ≡ filter q >>> filter p` | ≡ | `p`, `q` total | `5` |
| F5 | `filter p >>> filter p ≡ filter p` | ≡ | purity | `F4` |
| R1 | `rank ks >>> take 1 ≡ best ks` | ≡ | none | `R1` |
| R2 | `rank ks` is invariant under permutation of the input | ≡ on `Ok` | keys total | `9` |
| B1 | disjoint budget shares compose (see [feasibility.md](feasibility.md)) | — | `b₁ + b₂ ≤ B` | `B1` |
| AR | `add`/`sub` are exact or report `Overflow`; `min`/`max` never fail | — | none | `AR1`–`AR3` |
| IF1 | `if_ true_ P Q ≡ P` | ≡ | none | `IF1` |
| IF2 | `if_ false_ P Q ≡ Q` | ≡ | none | `IF2` |
| IF3 | `if_ c P P ≡ P` | ≡ | `c` total | `IF3`; non-law `C7` otherwise |
| PR1 | `both P Q >>> fst_ ≡ P` | ≡ | `Q` total | `PR1` |
| PR2 | `both P Q >>> snd_ ≡ Q` | ≡ | `P` total | `PR2` |
| PT1 | `partition p` = (`filter p`, `filter (not p)`), with the same first error as `filter p` | ≡ | purity | `PT1` |
| G1 | `S >>> guard p` returns `S` unchanged, `Accepted` iff every candidate of `S` satisfies `p`, and otherwise lists exactly the violators | — | none | `G1` |

### Proof sketches

**A1, A2.** `⟦Then(P, Q)⟧(s, x)` is `⟦P⟧(s, x)` if that is an error, else `⟦Q⟧(s, y)`; that is, Kleisli composition in the error monad. `Id` is its unit. A1 and A2 are the monad laws: unit, and associativity of bind. They hold exactly, errors included, and with pure getters even the step order of the trace is the same.

**F1, F2.** `Bool b` reads nothing and cannot fail. Filtering by constant `true` keeps every candidate in order, and by `false` keeps none.

**F3.** Both sides retain candidate `x` iff `p(x) = true` and `q(x) = true`. The left side keeps the subsequence of `X` where `p` holds, then the subsequence of that where `q` holds. A subsequence of a subsequence, kept in order, is the subsequence where `p ∧ q` holds. The right side's short-circuit `and_` keeps the same candidates, so the two are `≈d`.

For success: the left side fails iff some `x` has `p(x) = Err`, or some `x` with `p(x) = true` has `q(x) = Err`. The right side evaluates `q(x)` exactly when `p(x) = true` (short-circuit), so it fails under the same condition. Hence `≈s`.

The first error can differ. The left side evaluates `p` on all of `X` before any `q`; the right side interleaves. Counterexample **C4**: `X = [x₁, x₂]` with `p(x₁) = true`, `q(x₁) = Err`, `p(x₂) = Err`.

**F3'.** With total predicates, neither side fails, so `≈s` becomes `≡`.

**F4.** For total predicates, F3' on both sides together with `p ∧ q = q ∧ p` on Booleans. With partial predicates it fails: counterexample **C3** has `p(x) = Err` and `q(x) = false`. Then `q`-first never evaluates `p`, while `p`-first fails.

**F5.** The second `filter p` sees only candidates where `p` evaluated to `true` without error. By purity, it re-evaluates to `true` on each of them, so it keeps them all and cannot fail. Errors come only from the first pass, which is the same as `filter p`. Exact, given purity.

**R1.** Both sides evaluate every key of every candidate, in set order, and stop at the same first error. If none occurs, the order `(k₁, …, kₙ, id)` is a strict total order on distinct IDs. `rank` sorts by it and `take 1` returns its least element (or nothing for an empty set). `best` scans once, keeping the least element seen so far, which is also the unique least element. Exact.

**R2.** The final ID comparison makes the comparator a strict total order on any candidate set, because IDs are distinct. The sorted sequence of a finite set under a strict total order is unique, so it does not depend on the input order (and `stable_sort`'s stability is irrelevant).

**AR.** `Value.checked_add` and `checked_sub` detect overflow from the signs of the operands and the wrapped result. The tests compare them with an independent formulation (`x > max_int - y` for `y > 0`, and so on) on edge values.

**IF1–IF3.** `If` evaluates its condition, then exactly one branch. A literal condition cannot fail, so IF1 and IF2 hold exactly. For IF3, both branches are `P`, so the result is `⟦P⟧` whenever the condition evaluates. If the condition can fail, `if_ c P P` fails where `P` alone succeeds (C7).

**PR1, PR2.** `Both(P, Q)` is `⟦P⟧` then `⟦Q⟧`. Projecting the first component gives `⟦P⟧`'s value whenever `Q` succeeds; if `Q` is total, that is always. PR2 is symmetric, except that an error in `P` stops evaluation before `Q`, so it needs `P` total.

**PT1.** The first component is `filter p` by definition. `filter (not p)` keeps exactly the candidates where `p` is false, and evaluates `p` on the same candidates in the same order (purity). So it fails only if `filter p` already failed, which has stopped evaluation. Hence the pair splits the input exactly, and the first error is `filter p`'s.

**G1.** By the definition of `Guard`: it reads the selection and never rebuilds it.

## Stateful laws

| # | Law | Test |
|---|---|---|
| ST1 | `simulate` is deterministic: equal inputs give equal histories | `ST1` |
| ST2 | `all ts` gives the same memory for every order of `ts`; in particular `all [a := b; b := a]` swaps | `ST2`, `swap is simultaneous` |
| ST3 | round robin over a fixed set of `n` workers, with strictly increasing `now`, serves each exactly once in every `n` consecutive steps | `ST3` |
| ST4 | the GCRA limiter agrees with an independent implementation, and accepted times satisfy `aⱼ − aᵢ ≥ (j − i − (B − 1))·T` | `ST4` |
| ST5 | a rejected request leaves the limiter's memory unchanged | `ST5` |

**ST2.** By the two-phase semantics: right-hand sides are evaluated against the same pre-step memory, so their values do not depend on order. Writes go to distinct cells (otherwise the step fails whatever the order), and writes to distinct cells commute.

**ST3.** Invariant: after `k` steps, the `last_served` entries of the workers form a set of distinct ticks, and unserved workers read −1. The worker chosen at step `t` is the one with the smallest entry, which becomes `t`, the largest. So the workers are served in a fixed cyclic order: the order of first service is `seq` order, and each later choice is the worker served `n` steps earlier.

**ST4.** Let `tatₖ` be the value after the `k`-th acceptance. Each acceptance at `aₖ` sets `tatₖ = max(tatₖ₋₁, aₖ) + T ≥ tatₖ₋₁ + T`, so `tatⱼ ≥ tatᵢ + (j − i)·T`. Acceptance at `aⱼ` requires `tatⱼ₋₁ ≤ aⱼ + τ`, and `tatᵢ ≥ aᵢ + T`. Hence `aⱼ ≥ tatⱼ₋₁ − τ ≥ aᵢ + (j − i)·T − τ`, and with `τ = (B − 1)·T` this is the bound.

## Non-laws (counterexamples)

| # | Plausible but wrong | Why | Test |
|---|---|---|---|
| C1 | select the best, then guard it ≡ filter, then select | the best may be infeasible; guarding cannot find the next-best (README §8.3) | `C1` |
| C2 | independent policies may each use the full shared budget | jointly they can exceed it: 4 + 4 > 5 | `C2` |
| C3 | filters always commute | a partial predicate evaluated first can fail where the other order skips it | `C3` |
| C4 | filter fusion preserves the reported error | evaluation order changes which error comes first | `C4` |
| C5 | packings with equal membership and use are the same decision | the order is part of the proposal: `C, B` vs `B, C` | `C5` |
| C6 | `rank >>> take 1` before packing ≡ packing | truncation drops C, which would have fit | `C6` |
| C7 | `if_ c P P ≡ P` always | the condition is evaluated even when both branches agree, and can fail | `C7` |

## Rewrites

`lib/rewrite.mli` implements A1 (`eliminate_id`), A2 (`right_associate`), F1 (`drop_true_filters`), F3 (`fuse_filters`), R1 (`rank_take1_to_best`) and IF1/IF2 (`fold_conditions`). Every rewrite also applies inside `if_` and `both` branches (test `S3`, and a structural unit test). Each function's documentation states which relation it preserves. `simplify` composes them and therefore preserves `≈s`, but not `≡`, because of F3. Tests `S1` (total predicates: decisions equal) and `S2` (partial predicates: `≈s`) check it on random well-typed pipelines.

## Typing (README §10.3)

`test/compile_fail/` holds policies that must not type-check: `take` before `rank`, a Boolean rank key, packing an unranked set, a candidate-dependent budget, a candidate feature in an `if_` condition, a guard on an unranked set, a projection of a non-pair, a register write that reads a candidate feature, and building a raw private constructor. A positive control in the same directory must compile.
