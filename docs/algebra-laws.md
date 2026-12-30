# Algebra laws (v0.1)

Laws of the algebra implemented in `lib/`: `Id`, `Then` (`>>>`), `Filter`, `Rank`, `Take`, `Best`, `Greedy_pack`, `If`, `Both`/`Fst`/`Snd`, `Guard`/`Accept`/`Reject`, `Compute`, `Aggregate`/`Require`, over the expression language of `lib/expr.mli`. Semantics are in [semantics.md](semantics.md).

Property tests are **evidence, not proof**. Each law below has a proof sketch (hand-written; evidence levels as in [ADR 0020](adr/0020-evidence-and-assumptions.md)) against the reference semantics and, where it matters, a test name in `test/law_properties.ml` and `test/operator_laws.ml` (laws), `test/properties.ml` (primitive properties) or `test/counterexamples.ml` (non-laws).

## Equivalence

Write `⟦P⟧(s, X)` for the result of evaluating checked policy `P` on snapshot `s` and input `X`: either `Ok y` or `Err e`, where `e` is the first error. Three increasingly strong relations are used:

| Relation | `P ≈ Q` means, for all valid `s, X` | Written |
|---|---|---|
| Decision | if both are `Ok`, the values are equal | `≈d` |
| Decision + success | `≈d`, and `P` is `Ok` iff `Q` is `Ok` | `≈s` |
| Exact | `⟦P⟧(s,X) = ⟦Q⟧(s,X)`, including the error | `≡` |

"Equal values" means the observable output of [semantics.md](semantics.md): ordered IDs, plus `used`/`remaining` for allocations. Traces are never part of the equivalence.

**Which of these are equivalences.**
- `≡` is an equivalence relation, and a congruence: if `P ≡ Q`, then `P` can be replaced by `Q` inside any `>>>`, `if_` or `both`.
- `≈s` is also an equivalence relation. Transitivity: if `P ≈s Q` and `Q ≈s R`, the three succeed on the same inputs; where they all succeed, `P`'s value equals `Q`'s, which equals `R`'s. It is a congruence too. If `P ≈s Q`, then `P >>> T` and `Q >>> T` start from the same successes with equal values, so they continue identically. `T >>> P` and `T >>> Q` receive equal inputs. `if_` and `both` combine success and values componentwise.
- `≈d` is **not** an equivalence. It is reflexive and symmetric but not transitive when failures are allowed: if `Q` fails on every input, then `P ≈d Q` and `Q ≈d R` for any `P` and `R`. So `≈d` is a *compatibility* relation, and a chain of `≈d` steps proves nothing.

Consequently, every rewrite in `lib/rewrite.ml` preserves at least `≈s`, and `Rewrite.simplify` composes only such rewrites. `simplify ~preserve:Exact` uses only `≡` rewrites (it omits filter fusion), so it preserves `≡`. `~preserve:Decision_and_success` preserves `≈s`. The laws stated with `≈d` below are claims about single pairs of policies on all inputs. For total policies they coincide with `≈s`.

**Standing assumption (purity).** Feature getters are deterministic functions of `(s, candidate)` or `s`. All laws that re-evaluate or skip an expression depend on it. It is a contract on adapters, not something the library can check.

A predicate is **total** on `(s, X)` if it evaluates without error for every candidate of `X`.

**Machine-checked (ADR [0025](adr/0025-policy-formalization.md)).** A1, A2, F1, F2, R1, R2, IF1–IF3, PR1, PR2 and G1 are proved in Lean about a model of the semantics (`formal/PolicyAlgebra/Policy.lean`, `PolicyLaws.lean`): Proof (Lean) `a1_left`, `a1_right`, `a2`, `f1`, `f2`, `r1`, `r2`, `if1`, `if2`, `if3`, `pr1`, `pr2`, `g1`. R1 and R2 are proved for candidate sets with distinct identities (which `Candidate_set` guarantees); R2 is stated on successes. IF3, PR1 and PR2 are proved under the weaker hypothesis that the condition evaluates, or the other branch succeeds, on the input at hand. They hold for the OCaml code as far as the conformance tests show that it agrees with the model ([formal/ledger.md](formal/ledger.md)). The other laws below keep their hand-written evidence.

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

## Arithmetic and unit laws

| # | Law | Test |
|---|---|---|
| M1 | `mul` is the exact product, or `Overflow` exactly when it is out of range (checked against the CERT bound test) | `M1`, `multiplication edge cases` |
| M2 | `mul` commutes, failures included | `M2` |
| D1 | `div_floor a b` is the `q` with `0 ≤ a − q·b < b` (`b > 0`) or `b < a − q·b ≤ 0` (`b < 0`); `Division_by_zero` iff `b = 0`; `Overflow` iff `a = min_int, b = −1` | `D1` |
| D2 | `div_ceil` likewise, with the remainder on the other side | `D2` |
| D3 | `div_ceil a b = div_floor a b` iff `b` divides `a`, and otherwise exceeds it by 1 | `D3` |
| U1 | units form a commutative group under `mul` with identity `Unitless` and inverses via `div` | `U1` |
| TB1 | token bucket: in any window `[s, e]`, at most `capacity + rate·(e − s)` acceptances (nondecreasing time) | `TB1 TB2` |
| TB2 | token bucket: `0 ≤ tokens ≤ capacity` after every step | `TB1 TB2` |
| RB1 | retry with backoff agrees with a direct implementation | `RB1` |
| AS1 | over the replicas `[lo, hi]`, the autoscaler selects `clamp(⌈current·metric / target⌉, lo, hi)` | `AS1` |

**D1.** `Int64.div` truncates toward zero, so the remainder `r = a − t·b` has `a`'s sign. If `r = 0`, then `t` is exact. If `r ≠ 0` and `r` and `b` have different signs, the exact quotient lies in `(t − 1, t)`, so the floor is `t − 1`. Otherwise the floor is `t`. The test checks the defining inequality directly. To avoid overflow, it restricts `q` to `{t, t − 1}` and computes the remainder with wrapping arithmetic. That is exact, because two candidates in that window differ by one multiple of `b ≠ 0`.

**TB1.** Let `n(t)` be the tokens available just before a request at time `t`. Between two steps at `t₁ ≤ t₂`, the refill adds at most `rate·(t₂ − t₁)` and never exceeds `capacity`; each acceptance consumes 1 and requires `n ≥ 1`. Consider the acceptances in `[s, e]`. The first sees at most `capacity` tokens. The later ones together see at most `rate·(e − s)` more tokens. Each acceptance consumes one token, so there are at most `capacity + rate·(e − s)`.

**AS1.** For `r` in `[lo, hi]`, `shortfall(r) = max(0, D − r·T)` with `D = current·metric`. If `r* = ⌈D / T⌉ ≤ hi`, every `r ≥ max(lo, r*)` has shortfall 0. Every smaller `r` has positive shortfall. The tie-break by ascending `r` then selects `max(lo, r*)`. If `r* > hi`, all shortfalls are positive and decreasing in `r`, so `hi` is selected.

Exact rationals and `mul_div` (ADR 0022): laws W, FX1–FX3, Q0–Q5, RK0–RK1, U3 and DRF1–DRF2, and counterexamples C16 (rational associativity is only `≈s`) and C17 (rounded shares tie), are in [exact-arithmetic.md](exact-arithmetic.md).

## Multi-resource laws

Laws MR1–MR7 of vector packing and counterexamples C12–C14 (not monotone in the constraint set, not optimal, not scalarizable), with proofs, are in [multi-resource.md](multi-resource.md).

## Stateful laws

Composition laws for stateful policies (T1–T8, P1–P6, counterexamples C9–C11, randomness R1–R2), with proofs, are in [stateful-semantics.md](stateful-semantics.md). The laws below concern individual examples.


| # | Law | Test |
|---|---|---|
| ST1 | `simulate` is deterministic: equal inputs give equal histories | `ST1` |
| ST2 | `all ts` gives the same memory for every order of `ts`; in particular `all [a := b; b := a]` swaps | `ST2`, `swap is simultaneous` |
| ST3 | round robin over a fixed set of `n` workers, with strictly increasing `now`, serves each exactly once in every `n` consecutive steps | `ST3` |
| ST4 | the GCRA limiter agrees with an independent implementation, and accepted times satisfy `aⱼ − aᵢ ≥ (j − i − (B − 1))·T` | `ST4` |
| ST5 | a rejected request leaves the limiter's memory unchanged | `ST5` |
| N1 | `p >>> compute e ≡ compute e` when `p` is total | `N1`; non-law `C8` otherwise |
| PID1 | the PID example agrees with a direct implementation using the same integer rounding | `PID1 PID2` |
| PID2 | the PID output stays in `[u_min, u_max]` and the integral in `[−i_max, i_max]` | `PID1 PID2` |
| AS2 | the numeric autoscaler `compute(clamp(⌈current·metric / target⌉))` agrees with the ranking autoscaler | `AS2` |
| AG1 | `count`, `sum`, `min_of`, `max_of` over a set agree with list references, including the first error and the overflowing candidate | `AG1` |
| AG2 | `filter p >>> count Of_set` = the number of candidates satisfying `p` (total `p`) | `AG2` |
| AG3 | after `take k`, `require Of_selection Count Ge k` accepts iff at least `k` candidates were ranked, and never changes the selection | `AG3` |
| QU1 | quorum accepts iff at least `k` replicas are available, and then chooses the `k` with the lowest latency (ties by ID) | `QU1` |
| RNG1 | `uniform` lies in `[0, bound)` and is a function of its inputs | `RNG1`, known-answer vectors |
| RNG2 | no modulo bias (fixed-seed frequency test at bound `3·2⁶¹`) | `RNG2` |
| RNG3 | near-uniform for small bounds (fixed-seed chi-square) | `RNG3` |
| RNG4 | different streams, and different candidates, give different draws | `RNG4` |
| EG1 | epsilon-greedy with `ε = 0` is the greedy policy, for any memory | `EG1` |
| EG2–EG4 | `ε = 1` explores uniformly; `ε = 0.1` explores about 10% of the time; the bandit learns the better arm | `EG2…`, `EG4` |
| CA1 | the LRU cache (eviction decision plus access events) evicts exactly what a recency-ordered list evicts | `CA1` |
| CA2 | the LFU cache (ties by least recent access; count reset on eviction) evicts exactly what a count-and-recency table evicts | `CA2` |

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
| C8 | `p >>> compute e ≡ compute e` always | `compute` ignores its input, but `p` still runs, and its error is reported | `C8` |
| C15 | filter fusion is harmless for any getter | an effectful getter observes the interleaved read order: `filter p >>> filter q` and `filter (p && q)` select different candidates | `C15` |

## Rewrites

`Rewrite.simplify` takes the equivalence to preserve as a required argument: `Exact` (`≡`; no filter fusion) or `Decision_and_success` (`≈s`). Tests `S1`–`S4`. `lib/rewrite.mli` implements A1 (`eliminate_id`), A2 (`right_associate`), F1 (`drop_true_filters`), F3 (`fuse_filters`), R1 (`rank_take1_to_best`) and IF1/IF2 (`fold_conditions`). Every rewrite also applies inside `if_` and `both` branches (test `S3`, and a structural unit test). Each function's documentation states which relation it preserves. **Arbitrary getters** ([ADR 0017](adr/0017-dependency-classification.md)): every rewrite except F3 preserves the exact sequence of feature reads, so it is sound whatever the getters do (RW1, test `H9`). F3 reorders reads and is applied only when every fused feature is declared `Pure` (`C15`). `simplify` composes them and therefore preserves `≈s`, but not `≡`, because of F3. Tests `S1` (total predicates: decisions equal) and `S2` (partial predicates: `≈s`) check it on random well-typed pipelines.

## Typing (README §10.3)

`test/compile_fail/` holds policies that must not type-check: `take` before `rank`, a Boolean rank key, packing an unranked set, a candidate-dependent budget, a candidate feature in an `if_` condition, a guard on an unranked set, a projection of a non-pair, an aggregate over the wrong collection, a register write that reads a candidate feature, building a raw private constructor, and executing an unchecked transition or composition (ADR 0015). A positive control in the same directory must compile.
