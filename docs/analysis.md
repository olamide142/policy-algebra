# Static range and arithmetic-safety analysis

Decision record: [ADR 0023](adr/0023-range-analysis.md). Implementation: `lib/interval.ml` (the domain), `lib/analysis.ml` (the analysis), `Expr.eval_with` (evaluation under a valuation). Tests: `test/analysis_tests.ml`.

The analysis is the first member of a general policy-analysis framework:
- an abstract domain;
- transfer functions for every expression constructor;
- refinement by predicates;
- a policy walk;
- verdicts and explanations.

Later analyses (missingness, freshness, cost bounds) can reuse the environment, the walk and the report.

**Evidence.** Labels are as in [stateful-semantics.md](stateful-semantics.md) §0: **Proof** (hand-written, complete), **Sketch**, **Test**, **Assumption**. **Nothing here is machine-checked.** §10 lays the specification out for mechanization, and [proposals/formal-verification.md](proposals/formal-verification.md) proposes how.

## 1. Concrete semantics

**Values and valuations.** Let `ℤ₆₄ = [−2⁶³, 2⁶³ − 1]`. A *valuation* `ρ` maps each feature identity `f` to a value of its type (`ℤ₆₄` or `𝔹`) or to `⊥` (missing).
- For a candidate expression, `ρ` gives the features of one candidate and of the snapshot.
- `Expr.eval_with (lookup ρ)` evaluates an expression under `ρ`.
- `Expr.eval s c` is `eval_with` over the getters, so under assumption A3 (deterministic getters) every evaluation is `eval_with ρ` for `ρ = (f ↦ get f s c)`.
- There is one evaluator, so the analysis's witnesses are checked by the same code that runs policies.

**Results.** `⟦e⟧ρ ∈ Val + Err`. The errors that depend on values are:

```text
Missing_value     a feature read returns ⊥
Overflow          an integer result outside ℤ₆₄; a rational whose lowest terms do not fit
Division_by_zero  a zero divisor (div_floor, div_ceil, mul_div, rational ÷)
Invalid_bound     uniform with bound ≤ 0
Negative_cost     a packing cost or demand < 0
Negative_budget   a packing budget or limit < 0
```

**Evaluation order.**
- Operands are evaluated left to right, and the first error is the result.
- `and_` and `or_` short-circuit.
- Every arithmetic node computes its exact mathematical result and then checks it: `Overflow` if it is outside `ℤ₆₄`, and a zero divisor is checked after the operands have been evaluated.

Each erroring node is identified by its printed form (`Expr.to_string`), which is what `Error` reports.

## 2. Assumptions

An assumption set `A` gives each feature `f` a fact `(R_f, m_f)`, a range `R_f ⊆ ℤ` and a missingness flag:
- **from contracts** (`Analysis.of_registry`): `R_f` is the contract's `range`, or all of `ℤ₆₄` if it has none; `m_f` is true unless the contract says `Never_missing`;
- **otherwise:** `R_f = ℤ₆₄` and `m_f = true` (unknown);
- **explicitly:** `assume_feature`, or `assume_name` for memory invariants (§8);
- **for aggregates:** an optional bound `N` on the number of candidates.

The admissible valuations are

```text
Adm(A) = { ρ | for every f: ρ(f) ∈ R_f, or ρ(f) = ⊥ and m_f }
```

This is a *product*: the analysis treats features as independent.
- **Assumption A4:** contracts are true, so every real valuation is admissible.
- **Assumption A3:** getters are deterministic, so a feature read twice in one evaluation has one value.
- Correlations in real data that the contracts do not state are invisible to the analysis. That is limitation L4.

## 3. The interval domain

`Int♯ = {⊥} ∪ {[l, h] | l ≤ h, l, h ∈ ℤ}`, ordered by inclusion, with `γ(⊥) = ∅` and `γ([l, h]) = {x | l ≤ x ≤ h}`.
- "Unknown" is `[−2⁶³, 2⁶³ − 1]`.
- Endpoints are exact integers (`Wide`, magnitudes `< 2¹²⁷`), never 64-bit words, so the domain itself cannot overflow.

| # | Transfer function | Soundness statement (for `x ∈ γ(a)`, `y ∈ γ(b)`) | Evidence |
|---|---|---|---|
| I1 | `a ⊔ b` = hull, `a ⊓ b` = intersection | `γ(a) ∪ γ(b) ⊆ γ(a ⊔ b)`; `γ(a ⊓ b) = γ(a) ∩ γ(b)` | Proof; Proof (Lean) `Ival.mem_join_*`, `mem_meet`, `mem_of_meet` |
| I2 | `[l₁, h₁] + [l₂, h₂] = [l₁+l₂, h₁+h₂]`; `−` as `[l₁−h₂, h₁−l₂]` | `x ± y ∈ γ(a ± b)` | Proof (monotonicity of `+`); Proof (Lean) `Ival.mem_add`, `mem_sub` |
| I3 | `×`: the hull of the four corner products | `x·y ∈ γ(a × b)` | Proof (bilinear: on a box, the extremes of `x·y` are at corners); Proof (Lean) `Ival.mem_mul` |
| I4 | `min`, `max` endpoint-wise | `min(x, y) ∈ γ(min♯(a, b))` | Proof; Proof (Lean) `Ival.mem_min`, `mem_max` |
| I5 | `div_ρ(a, b)`: split `b` into `b ∩ (−∞, −1]` and `b ∩ [1, ∞)`; the hull of `ρ(corner / corner)` over each part | for `y ≠ 0`, `ρ(x / y) ∈ γ(div_ρ(a, b))` | Proof: on a part, `y` has one sign, so `x / y` is monotone in each argument; every `ρ ∈ {⌊⌋, ⌈⌉, half-even}` is monotone; so the extremes are at corners. Proof (Lean) `Ival.mem_div`, `mem_divQ` |
| I6 | `clip(a) = a ⊓ ℤ₆₄` | the results that survive an overflow check | Proof; Proof (Lean) `Ival.mem_clip` |
| I7 | `width(a) = max(sw(l), sw(h))`, with `sw(x)` the least `w` such that `−2^(w−1) ≤ x < 2^(w−1)` | every `x ∈ γ(a)` fits in `width(a)` bits | Proof (`sw` is monotone in `x` for `x ≥ 0` and antitone for `x < 0`); Proof (Lean) `Ival.sfits_width_of_mem` |

**Booleans.** `𝔹♯ = {(t, f)}` records whether `true` and `false` are possible. Comparisons of intervals decide them from endpoints. For example, `x < y` may be true iff `l₁ < h₂`, and may be false iff `l₂ ≤ h₁`. Evidence: Proof.

**Rationals.** `Q♯ = (V, N, D)`:
- `V` is an integer interval containing the value, rounded outward;
- `N` and `D` are intervals for the numerator and the denominator in lowest terms.

For `+` (and likewise `−`, `×`, `÷`):

```text
N_exact = N₁·D₂ + N₂·D₁     D_exact = D₁·D₂            (interval arithmetic, exact)
N' = clip([min(l_N, 0), max(h_N, 0)])     D' = clip([1, max|D_exact|])
V' = clip(V₁ + V₂) ⊓ [min(l_N', 0), max(h_N', 0)]
Overflow impossible  if  max|N_exact| ≤ 2⁶³ − 1  and  max|D_exact| ≤ 2⁶³ − 1
```

| # | Claim | Evidence |
|---|---|---|
| Q♯1 | Lowest terms keep the sign and shrink the magnitude, so `N' ⊇` the possible reduced numerators and `D' ⊇` the denominators. `|value| ≤ |numerator|` since `D ≥ 1`. | Proof; Proof (Lean) `mem_reducedNum`, `mem_reducedDen` |
| Q♯2 | The overflow condition is **sufficient**: if the unreduced pair fits, the reduced pair fits. It is not necessary (L3). | Proof; Proof (Lean) `fitsQ_of_rationalCheck` |
| Q♯3 | `÷` adds `Division_by_zero` iff `0 ∈ N₂`. The numerator of a value is 0 iff the value is 0, so `N₂` is exact here, while `V₂` is not. | Proof; Proof (Lean), case `div` of `ratOp_sound` |
| Q♯4 | Rational comparisons use `V`, rounded outward. That is sound, and coarser than exact (L5). | Proof; Proof (Lean) `cmpAbs_soundQ` |
| Q♯5 | `round_ρ(q) ∈ V`: `V` is an integer interval containing `q`, and `ρ(q)` lies between `⌊q⌋` and `⌈q⌉`. | Proof; Proof (Lean) `roundQ_between` |

## 4. Abstract semantics

An abstract environment `E` maps features to facts `(R, m)`, or is `Unreachable`. `γ(E) = {ρ ∈ Adm | ρ(f) ∈ R_f ∪ {⊥ if m_f}}`, and `γ(Unreachable) = ∅`.

`⟦e⟧♯E` computes an abstract value and, for each node `n` that can fail, one **check** per failure kind. A check has a status:
- **Impossible:** no `ρ ∈ γ(E)` reaching `n` fails there.
- **Certain:** every `ρ` reaching `n` fails there. This does not say that any `ρ` reaches `n`.
- **Possible:** neither was shown.

| Node | Checks |
|---|---|
| feature read `f` | `Missing_value`: Possible iff `m_f` |
| `+`, `−`, `×` | `Overflow`: Impossible iff the exact interval ⊆ `ℤ₆₄`; Certain iff it is disjoint from `ℤ₆₄` |
| `div_floor`, `div_ceil` | `Division_by_zero` iff `0 ∈` divisor (Certain iff the divisor is `{0}`); `Overflow` as above (covers `min_int / −1`) |
| `mul_div ρ a b c` | the product `P = a × b` is exact (`≤ 2¹²⁶`); `Division_by_zero` iff `0 ∈ c`; `Overflow` iff `div_ρ(P, c) ⊄ ℤ₆₄` |
| `uniform` | `Invalid_bound` iff the bound may be `≤ 0`; result `[0, h − 1]` |
| rationals | as §3 |
| `and_ l r` | `r` is analysed in `assume(E, l, true)`; `or_ l r` in `assume(E, l, false)` |

**Theorem S1 (soundness of expressions).** For every `ρ ∈ γ(E)`:
1. if `⟦e⟧ρ = Ok v`, then `v ∈ γ(⟦e⟧♯E)`;
2. if `⟦e⟧ρ = Error k`, raised at node `n`, then the check `(n, k)` is not Impossible.

*Evidence:* **Proof (Lean)** `soundI`, `soundB`, `soundQ` (mutual with S2), by structural induction on `e` using I1–I7 and Q♯1–Q♯5, about the Lean model of `⟦·⟧` and `⟦·⟧♯` (`formal/PolicyAlgebra/Soundness.lean`). Hypotheses: `ρ ∈ γ(E)` (A4), draws within their bound, 64-bit literals. Conclusion 2 is stated as: the error's kind has a check that is not Impossible. Test AN-S checks both conclusions on random expressions, assumptions and valuations, against the real evaluator; the conformance tests check that the OCaml analysis computes the model's checks ([formal/conformance.md](formal/conformance.md)).

## 5. Refinement

`assume(E, b, t)` returns an environment containing every valuation under which `b` evaluates to `t`:
- `not` swaps `t`.
- `and_`:
  - `t = true`: refine by `l`, then by `r`;
  - `t = false`: `assume(E, l, false) ⊔ assume(assume(E, l, true), r, false)`.
- `or_` is dual to `and_`.
- A comparison `x ⋈ y`:
  - It refines a feature operand by the other operand's interval, for example `x < y` gives `x ≤ max(y) − 1`. Negation is exact on integers: `¬(x < y) ⟺ x ≥ y`, and `≠` gives no refinement.
  - Both operands were evaluated, so every feature they read is present.
  - If the comparison cannot have outcome `t`, the result is `Unreachable`.
- A Boolean feature is refined to `{t}`.
- Rational comparisons refine presence only (L5).

**Theorem S2.** `{ρ ∈ γ(E) | ⟦b⟧ρ = Ok t} ⊆ γ(assume(E, b, t))`.

*Evidence:* **Proof (Lean)** `assumeSound`, by induction on `b`. The comparison case uses that `x ⋈ y` with `y ∈ [c, d]` implies `x` is in the half-line given by `bound_for` (`boundFor_sound`). The test AN17 pins every comparison and negation at its boundary, and AN-P checks random connectives against concrete runs.

**`update` and unreachability.** `update` turns a fact into `Unreachable` only when its range is empty **and** it does not allow a missing value: a missing value is still possible when the range is empty. Until M4 the test was the range alone, which is sound only under a caller discipline (refinement narrows a feature only after an evaluation has read it, so it is present). The invariant is now in `update` itself, so the Lean lemma `inEnv_update` has no side condition and no caller has to meet one (ADR [0025](adr/0025-policy-formalization.md)).

**Policies.** The walk threads **two** environments and a *path*, the conditions known to hold on reaching a stage:
- the **candidate environment** `E`, what holds of every candidate that reaches the stage. Candidate expressions (filters, keys, costs, demands, guards, aggregated expressions) are analysed under it;
- the **context environment** `C`, what holds of the snapshot. Context expressions (`greedy_pack`'s budget, `pack`'s limits, `compute`, `if_` conditions, `min_of`/`max_of` defaults, `require` thresholds) are analysed under it.

The stages refine them as follows:
- `filter p`: later stages see `assume(E, p, true)`, and the path gains `p`. **`C` is unchanged**: a context expression is evaluated whether or not any candidate passed the filter;
- `if_ c P Q`: `P` sees `assume(E, c, true)` and `assume(C, c, true)`; `Q` the `false` versions; afterwards, the joins. Refining `E` by a context condition needs A7 below;
- `both`: the joins of both branches;
- `guard`: no refinement, since a violation is not a failure;
- packing and aggregates: they add their implicit checks: negative cost or budget, and a partial-sum overflow for `sum` (`x × [0, N]`, or Possible if `N` is unknown).

Packing's own subtraction `remaining − c` cannot fail: `0 ≤ c ≤ remaining` is checked first (Proof, comment in `allocation.ml`).

**Assumption A7 (context consistency).** An `if_` condition has the same value under a candidate's valuation as under the snapshot's. A context expression reads only the snapshot (OCaml's abstract `scope` type), so this holds when the candidate valuation includes the snapshot's values, as `Expr.eval` does.

**Theorem S3.** For a well-formed policy, every evaluation whose snapshot lies in `γ(C)` and whose candidates lie in `γ(E)` either succeeds, with its output candidates in the output candidate environment and its snapshot in the output context environment, or fails with an error whose kind is flagged (not Impossible) among the walk's checks.

*Evidence:* **Proof (Lean)** `s3` (`formal/PolicyAlgebra/PolicyAnalysis.lean`), by induction on the policy, about the Lean model of `Eval` (`Policy.lean`) and of the walk. Hypotheses: A4 for the snapshot and the candidates, draws within their bound, A7, the candidate bound `N` for sums, well-formedness (counts non-negative, distinct resource names, 64-bit literals). A3 is built in: valuations are functions. Test AN-P and AN20.

**Counterexample C18: one environment is unsound.** Before M4, the walk used a single environment for both kinds of expression. Then `filter (cap ≤ 10) >>> compute (cap + (max_int − 10))`, with `cap ∈ [0, max_int]`, was Proven safe: the filter narrowed `cap` to `[0, 10]` for the `compute`. But `compute` reads the snapshot, and on an input where no candidate passes, `cap` can be anything, so the addition overflows. The same holds for a `min_of` default. Lean: `c18_old_safe` (the old walk flags nothing), `c18_fails` (both policies fail), `c18_flagged` (the corrected walk flags them). The OCaml analysis was corrected (ADR [0025](adr/0025-policy-formalization.md)); AN20 checks, exhaustively over a grid of filters and capacities, that nothing Proven safe fails.

**Known incompleteness.** A context site's path still records the filters before it, so the witness search only tries values that pass them. For C18-like policies the verdict is therefore Inconclusive, not Proven unsafe. This loses precision, never soundness: the checks themselves are computed under `C`.

## 6. Verdicts

| Verdict | Meaning | Established by |
|---|---|---|
| **Proven safe** | No admissible evaluation fails with any of the §1 kinds. | Every check of every reachable node is Impossible. A *proof* (S1–S3), never a search. |
| **Proven unsafe** | Some admissible valuation makes evaluation fail. | A **witness**: a valuation, found by searching values at and near the range ends, that satisfies the path's conditions and makes the site's expression fail when run by `Expr.eval_with`. The witness is checked by the evaluator, not by the abstraction. |
| **Inconclusive** | Neither. | All open checks are listed, with reasons. |

**Theorem V1 (proven safe).** If the verdict is Proven safe, then for every admissible valuation, and for policies every admissible candidate set, evaluation does not fail with a §1 kind.

*Evidence:* Proof from S1–S3, since no check is Possible or Certain at any reachable node. **Assumptions:** A3, A4, and for sums, the candidate bound. For expressions, **Proof (Lean)** `v1_safe`, `v1_safeB`, `v1_safeQ`: if every check of `⟦e⟧♯(top_env contracts)` is Impossible, then every valuation the contracts admit evaluates without error. For policies, **Proof (Lean)** `v1_policy`, from S3: if every check of the walk from `top_env` is Impossible, every admissible evaluation succeeds (same hypotheses as S3).

**Theorem V2 (proven unsafe).** If the verdict is Proven unsafe with witness `ρ`, then `ρ ∈ Adm(A)`, and evaluating the site under `ρ` after the path's conditions fails.

*Evidence:* **Proof (Lean)** `v2`, `v2B`, `v2Q` (`formal/PolicyAlgebra/Witness.lean`):
- Environments only refine: `assume_le`, `walk_le`. Every environment the walk computes is below `top_env`.
- A witness whose values lie in the facts of an environment below `top_env`, completed by any admissible valuation for the features it does not mention, is admissible (`ov_admissible`). This needs some admissible valuation to exist, which is a hypothesis.
- The path conditions and the failure are observed by re-evaluation, as `search` does.

The features a witness does not mention read as missing in OCaml. `search` lists every dependency of the site and its path, so they are never read, and completing them changes nothing the evaluation sees: a Sketch. How `search` picks candidate values is not modelled and is not complete.

For a policy, the failing evaluation is that of a set containing one candidate with the witness's values, for whom the path's filters hold. Test AN-W replays every witness through the *ordinary* evaluator with real getters.

**No safety from search.** If the search finds nothing, the verdict is Inconclusive. L1, L2, L3 and L5 are expressions that never fail and are reported Inconclusive.

**Runtime checks.** The evaluator checks every operation, always. `required_checks` lists every check that is not Impossible, and only the others may ever be elided by a backend.

**Node-specific S1 (check elimination).** Removing each check that is Impossible at its own node does not change the result. **Proof (Lean)** `optI_eq`, `optB_eq`, `optQ_eq` (`formal/PolicyAlgebra/CheckElim.lean`): the evaluator `optI/B/Q`, which skips exactly those checks (an overflow test, a zero-divisor test, a missing-value test, a bound test), returns what the checked evaluator returns, value or error, for every valuation in `γ(E)`. So a compiler may drop any subset of the Impossible checks, each one individually. This is about the model; a backend that drops checks needs its own correspondence argument.

## 7. Bit widths

The report's `width` is the maximum `width(·)` over every value of every reachable node:
- feature reads, literals and results;
- exact intermediates before overflow checks;
- `mul_div` products;
- the unreduced numerators and denominators of rational operations;
- the cross-products `n₁·d₂` of rational comparisons, and of rational rank keys, which `Ranked` compares by cross-multiplication;
- implicit sums.

**Theorem W1.** For every admissible evaluation, every value the evaluator computes, including the exact intermediate of an operation that then fails its overflow check, fits in `width` bits of two's complement.

*Evidence:* For expressions, **Proof (Lean)** `widthI`, `widthB`, `widthQ`. The trace `traceI/B/Q` lists every value the evaluation computes: literals, feature values, each operation's exact result before its overflow check, `mul_div`'s product and quotient, roundings, the unreduced numerator and denominator of each rational operation, the reduced results, and the cross-products of rational comparisons. Each of them fits in the reported width. For policies (rank keys, implicit sums), Sketch from I7 and S3. Test AN-B checks it against the independent decimal oracle on random integer expressions. AN16 checks the rational cross-products.

**What this enables.** A lowering may use a `width`-bit datapath with no change of semantics, keeping the overflow checks listed by `required_checks`, which compare against the 64-bit range. Measured:
- the PID example, under the assumptions of AN18, needs **27 bits**;
- DRF's share ranking needs **41 bits**, because its cross-products reach 10¹².

**Not covered:**
- `gcd` reduction inside rational operations works on the unreduced pair and needs no more bits.
- `uniform`'s hashing is 64-bit by specification (ADR 0011).
- Counters and lengths are not values.

## 8. Memory invariants

A stateful decision reads memory, and no contract describes memory. An **invariant** assigns each cell a range (`assume_name "memory.<schema>.<cell>"`). `Analysis.transition` checks the *inductive step*: under the assumptions, every value written to a cell lies in its range.
- Through `seq`, a written cell's fact becomes the join of the old fact and the written range.
- Through `when_`, both outcomes are joined.

**Theorem M1.** Suppose:
- the initial memory satisfies the invariant (the base case, the caller's to check);
- every step's inputs are admissible;
- `transition` reports `inductive` for the decision transition and the event transition.

Then every memory of every run satisfies the invariant, and the decision's analysis under the same assumptions holds at every step.

*Evidence:* The preservation argument is **Proof (Lean)** (`formal/PolicyAlgebra/Invariants.lean`):
- `runEpochs_holds`: from a memory that satisfies a per-cell invariant, every memory committed by a run of decision and event epochs satisfies it, if every write site writes a value in range whenever the memory it reads satisfies the invariant (`TrInv`). A failed epoch commits nothing (`runEpochs_error`).
- `write_in_range`: the per-write check that `Analysis.transition` performs (written range ⊆ invariant range, under an environment containing the current memory) implies that condition for the write, by S1.

The OCaml walk's threading of facts through `seq` and `all` (the join of old and written ranges) is not modelled; that it computes environments containing the memory is a Sketch. AN18 shows the PID example safe, with its invariants (`integral ∈ ±500`, `prev_error ∈ ±1000`) inductive. A range the clamp does not maintain is reported "not shown". Relational invariants (L6) are outside the theorem: `rel_counterexample` shows that `all [x := y, y := x]` breaks `x ≤ y` although each part keeps it.

## 9. Limitations and counterexamples

| # | Limitation | Example (test) | Verdict |
|---|---|---|---|
| L1 | Intervals are non-relational: `a < b` does not give `b − a ≥ 1` | `filter (a < b) >>> rank [1 / (b − a)]` never fails (checked exhaustively) | Inconclusive |
| L2 | Repeated reads are independent: `a − a` is treated as `[l − h, h − l]` | `sub a a` over all of `ℤ₆₄` | Inconclusive |
| L3 | Rational representability is a sufficient condition | `a/2⁶² + a/2⁶²` always reduces to `a/2⁶¹` | Inconclusive |
| L4 | Contracts are independent: an unsafe verdict is relative to them | `1 / (a − b)` with the data always `a = b + 1` | Proven unsafe (witness `a = b`) |
| L5 | Rational comparisons do not refine ranges | `filter (a/1 > 0) >>> rank [1 / a]` | Inconclusive |
| L6 | Relational invariants are not expressible | DRF: `used + demand ≤ capacity` | invariant "not shown" (AN19) |
| L7 | Witnesses for packing and for multi-candidate sums are not searched (they need several candidates) | AN13 | Inconclusive |
| L8 | Event-driven and multi-step behaviour is covered only through invariants (§8), not by unrolling | | |

The remedies are known and deferred:
- relational domains (octagons, polyhedra) for L1, L2 and L6;
- exact rational intervals for L3 and L5;
- multi-candidate witnesses for L7.

## 10. Specification for mechanization

The objects and statements, in the order a proof assistant would need them. In this list, *assume* means a hypothesis of the theorem, not an axiom of the development.

1. `Val := ℤ | 𝔹 | ℚ` (mathematical); `Err` as in §1; `Res := Val + Err`.
2. The expression syntax as an inductive family indexed by result type; `eval : Valuation → Expr τ → Res τ`, with the order of §1. Integers are mathematical, with a range check `ℤ₆₄` after each operation; rationals are `ℚ` with a representability predicate.
3. `Adm(A)` as a predicate on valuations.
4. `Int♯` with `γ`; lemmas I1–I7; `Q♯` with Q♯1–Q♯5; `𝔹♯`.
5. `eval♯ : Env♯ → Expr τ → Abs τ × Checks`; theorem S1.
6. `assume`; theorem S2. Policies: `walk`; theorem S3 (needs a formal policy semantics: [semantics.md](semantics.md) and [stateful-semantics.md](stateful-semantics.md)).
7. Verdicts: V1 (from S1–S3), V2 (by computation on the witness).
8. Widths: W1. Invariants: M1.

**Status (ADR [0024](adr/0024-formal-verification.md), [0025](adr/0025-policy-formalization.md)).** Items 1–6, V1 for expressions and policies, V2, W1 for expressions, the node-specific form of S1, and the preservation part of M1 are machine-checked in Lean (`formal/`; [formal/ledger.md](formal/ledger.md)). W1 for policies, the witness search, and the OCaml transition walk are not.

**Trusted, not covered by such proofs:** the OCaml code (`Wide`, `Interval`, `Analysis`, `Expr`). It is tested against the model: by the cross-language conformance tests ([formal/conformance.md](formal/conformance.md)), and by AN-S, AN-W, AN-B, AN-P and the decimal oracle. It is not derived from the model.

## 11. Evidence summary

| Test | Checks |
|---|---|
| AN-S | S1 (both conclusions), on random integer and rational expressions, against `Expr.eval` |
| AN-W | V2: witnesses replay through the evaluator with real getters |
| AN-B | W1, against the decimal oracle; the oracle agrees with the evaluator |
| AN-P | S2, S3 and V1 on random filters (`not`, `and`, `or`) followed by random keys, against `Eval` |
| AN1–AN19 | Verdicts, ranges, widths, explanations, refinement at every boundary (AN17), the PID and DRF examples |
| AN20 | C18: filters do not refine context expressions; exhaustive over filters `cap ⋈ k` and capacities, nothing Proven safe fails |
| L1–L5 | Limitations, each with a check that the expression is in fact safe where the verdict is Inconclusive |

**Mutation testing.** I introduced 26 faults into the domain, the transfer functions, the refinement, the verdict logic, the widths and the walk. Each is now caught by a test. Six survived at first, which led to:
- AN17, for refinement at the boundary;
- random connectives in AN-P;
- literal widths in AN-B;
- AN16, for rational comparison widths.
