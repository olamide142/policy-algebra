# Stateful policy algebra: formal semantics

This document gives the meaning of stateful policies, their memory updates and their composition, and states the laws that hold between them. The pure algebra ([semantics.md](semantics.md), [algebra-laws.md](algebra-laws.md)) is a subset and is unchanged: a stateful policy's *decision* is an ordinary pure policy over an environment, so every pure law applies to it as before.

Implementation: `lib/transition.ml` (deltas), `lib/stateful.ml` (one policy), `lib/compose.ml` (composition). Tests: `test/stateful_laws.ml` (T1–T8, P1–P6, C9–C11, R1–R2), with the earlier stateful laws in `test/stateful_tests.ml`, `test/cache_tests.ml` and `test/random_tests.ml`. Decision record: [ADR 0012](adr/0012-stateful-composition.md).

## 1. Memory, cells and deltas

**Memory and cells.** Memory `m ∈ M` is the adapter's own type, observed only through declared *cells*: a register `r`, or an entry `T[k]` of a table `T`. Accessors must be **lawful lenses**, for cells `c ≠ c'`:

```text
get (set m c v) c  = v          (read what you wrote)
get (set m c v) c' = get m c'   (writing one cell leaves the others alone)
set (set m c v) c v' = set m c v'   (the last write wins)
```

These are adapter contracts, like purity of feature getters. The library assumes them and cannot check them.

**Deltas.** A delta `δ` is a finite partial map from cells to values, written as the list of its writes. Three operations:
- `m ⊕ δ`: apply every write. By the lens laws the order of writes to *distinct* cells does not matter, so `⊕` is well defined.
- `δ₁ ⊎ δ₂`: disjoint union, defined iff `dom δ₁ ∩ dom δ₂ = ∅`. Otherwise the result is the error `Conflicting_write(c)`, for the first cell `c` of `δ₂` that is also in `δ₁`.
- `δ₁ ▷ δ₂`: override. It contains `δ₂`'s writes, plus `δ₁`'s writes to cells not in `dom δ₂`.

**Facts.**
- (D1) `∅` is a unit for `⊎` and `▷`.
- (D2) `▷` is associative.
- (D3) `⊎` is associative and commutative where defined. Which conflict is *reported* depends on the order.
- (D4) If `dom δ₁ ∩ dom δ₂ = ∅`, then `δ₁ ⊎ δ₂ = δ₁ ▷ δ₂`.
- (D5) `m ⊕ (δ₁ ▷ δ₂) = (m ⊕ δ₁) ⊕ δ₂`, by the lens laws.

## 2. Transitions

An environment is `e = (s, m, o)`: snapshot, memory and outcome. A transition `t` denotes `⟦t⟧(e) ∈ Err + Δ`. Expressions `E` are pure, and their errors are the expression errors of [semantics.md](semantics.md).

```text
⟦set r E⟧(e)          = { r ↦ E(e) }
⟦set_each T E⟧(e)     = { T[x] ↦ E(e, x) | x ∈ selected(o) }       (IDs distinct)
⟦when C t⟧(e)         = if C(e) then ⟦t⟧(e) else ∅
⟦all [t₁ … tₙ]⟧(e)    = ⟦t₁⟧(e) ⊎ … ⊎ ⟦tₙ⟧(e)                    (left to right)
⟦seq t₁ t₂⟧(e)        = δ₁ ▷ ⟦t₂⟧(e[m := m ⊕ δ₁])   where δ₁ = ⟦t₁⟧(e)
unchanged             = all []  = ∅
```

**Errors.** Right-hand sides and conditions are evaluated left to right, and the first error is the result. In `all`, every part is evaluated first and the unions are taken afterwards, so evaluation errors take precedence over conflicts. `apply e t = m ⊕ ⟦t⟧(e)`.

**Atomicity.** An error yields no delta, so a failing transition writes nothing.

**Static read and write sets.** `R(t)` and `W(t)` are the cell names that `t` may read or write; a table counts as one cell. They over-approximate the dynamic sets, so the side conditions below are sufficient, not necessary.

## 3. Policies and steps

A stateful policy `A = (D, obs, T, E)` has:
- a decision `D`, a pure policy over environments;
- a summarizer `obs`;
- a decision transition `T`;
- an event transition `E`.

```text
step_A(s, X, m)  = (y, ⟦T⟧(s, m, obs y))   where y = ⟦D⟧((s, m, ∅), X)
react_A(s, X, m) = ⟦E⟧(s, m, X as the selection)
```

A step returns a decision and a delta. `m ⊕ δ` is a **proposal**: whether to commit it is the caller's decision.

`R(A)` is the set of memory cells read by `D`, `T` and `E`. `W(A) = W(T) ∪ W(E)`. Outcome features may not appear in `D` (checked by `Stateful.check`).

**Composition** (`Compose`):

```text
step_{par A B}(s, X, m) = ((y_A, y_B), δ_A ⊎ δ_B)
       where (y_A, δ_A) = step_A(s, X, m),  (y_B, δ_B) = step_B(s, X, m)
step_{seq A B}(s, X, m) = ((y_A, y_B), δ_A ▷ δ_B)
       where (y_A, δ_A) = step_A(s, X, m),  (y_B, δ_B) = step_B(s, X, m ⊕ δ_A)
```

Components are evaluated in order, and the first error is the result. `react` combines components' event deltas in the same way.

## 4. Equivalence

As in [algebra-laws.md](algebra-laws.md):
- `≡` compares results exactly, errors included.
- `≈s` compares success, and values where both succeed. It is an equivalence and a congruence.

For stateful policies, the result of a step is the decision together with the proposed memory.

**Randomized policies.** A draw is a function of the seed (part of the snapshot), the stream name and the candidate, so a randomized policy is a deterministic function of its inputs. `≡` therefore means equality *for every seed* (sample equivalence). A weaker relation is **distributional equivalence** `≈𝒟`: for every fixed rest of the snapshot, the outputs have the same distribution over seeds.
- `≡` implies `≈𝒟`.
- The converse fails (R2): `uniform[s1](6)` and `uniform[s2](6)` are equal in distribution but differ on some seed.

All pure laws hold for randomized policies with `≡`, because `uniform` is a pure expression.

## 5. Laws

### Transitions

| # | Law | Relation | Condition |
|---|---|---|---|
| T1 | `all [t] = t`, `seq unchanged t = t = seq t unchanged` | ≡ | none |
| T2 | `seq (seq a b) c = seq a (seq b c)` | ≡ | none |
| T3 | `all [all [a; b]; c] = all [a; b; c] = all [a; all [b; c]]` | ≈s, equal values | none |
| T4 | `all [a; b] = all [b; a]` | ≈s, equal values | none |
| T5 | `seq a b = all [a; b]` | ≡ | `W(a) ∩ (R(b) ∪ W(b)) = ∅` |
| T6 | `seq a b = seq b a` | ≈s | T5's condition both ways |
| T7 | `when c (all ts) = all (map (when c) ts)` | ≡ | `ts` nonempty |
| T8 | `when c (seq a b) = seq (when c a) (when c b)` | ≡ | `W(a) ∩ R(c) = ∅` |

**Proofs.**
- **T1.** `⟦all [t]⟧ = ∅ ⊎ ⟦t⟧ = ⟦t⟧` (D1). `⟦seq unchanged t⟧(e) = ∅ ▷ ⟦t⟧(e[m := m ⊕ ∅]) = ⟦t⟧(e)`. Symmetrically for `seq t unchanged`.
- **T2.** Let `δa = ⟦a⟧(e)`, `δb = ⟦b⟧(e[m ⊕ δa])` and `δc = ⟦c⟧(e[m ⊕ δa ⊕ δb])`.
  - The left side computes `(δa ▷ δb) ▷ δc`, with `c` read at `m ⊕ (δa ▷ δb)`, which is `m ⊕ δa ⊕ δb` by D5.
  - The right side computes `δa ▷ (δb ▷ δc)`, with `b` read at `m ⊕ δa` and `c` at `(m ⊕ δa) ⊕ δb`.
  - These are equal by D2. Both sides evaluate `a`, then `b`, then `c`, so errors coincide.
- **T3, T4.** The parts read the same environment, so their deltas are the same on both sides, and the result is the same union where it is defined (D3). Both sides fail exactly when some part fails or two parts write a common cell.
  - Nesting reports an inner conflict before later parts are evaluated, and reordering changes which conflict is reported, so errors can differ. Hence `≈s`.
- **T5.** `b` reads nothing `a` writes, so by the lens laws `⟦b⟧(e[m ⊕ δa]) = ⟦b⟧(e)`, errors included. `W(a) ∩ W(b) = ∅`, so the union is defined and equals the override (D4). Both sides evaluate `a` and then `b`.
- **T6.** Apply T5 in both directions and use T4.
- **T7.** On both sides `c` is evaluated against the same environment, first. If it fails, both fail with that error. If it is false, both give `∅`. If it is true, both give `⊎ ⟦tᵢ⟧`.
- **T8.** On the right side, the second `when` evaluates `c` at `m ⊕ δa`. That equals its value at `m`, since `c` reads nothing `a` writes. So `c` decides both branches identically.

**Counterexamples.**
- **C9.** `seq (a := b) (b := a)` copies, but `all [a := b; b := a]` swaps (T5's condition fails: `b` reads `a`).
- **C10.** `seq (a := 1) (a := 2)` gives `a = 2`, but `all [a := 1; a := 2]` is `Conflicting_write a`.
- **C11.** `when (a < 2) (seq (a := 5) (b := 9))` writes `b`, but `seq (when (a < 2) (a := 5)) (when (a < 2) (b := 9))` does not: T8's condition fails.

### Policies

| # | Law | Relation | Condition |
|---|---|---|---|
| P1 | `par A B = swap ∘ par B A` | ≈s | none |
| P2 | `seq` is associative, up to re-pairing outputs; `par` likewise | ≡ (`seq`), ≈s (`par`) | none |
| P3 | `seq A B = par A B` | ≡ | `W(A) ∩ (R(B) ∪ W(B)) = ∅` |
| P4 | `of_pure p` reads and writes no memory; in `par` with `B`, its output is `⟦p⟧` and the memory is `B`'s alone | ≡ | none |
| P5 | if `T = when accepted T'` and the decision rejects, the step proposes `m` unchanged | ≡ | none |
| P6 | `step` then `react` = `react` then `step` (decision and memory) | ≈s | `W(E) ∩ (R(D) ∪ R(T) ∪ W(T)) = ∅` and `W(T) ∩ R(E) = ∅` |

**Proofs.**
- **P1–P3.** These are T4, T2 and T5 lifted to whole steps. A decision reads memory only through memory features, which are included in `R(A)`, so under P3's condition `B`'s *decision* is also the same at `m` and at `m ⊕ δ_A`.
- **P4.** `of_pure p` maps `p`'s features through `env ↦ env.snapshot`, so `R = W = ∅` and `⟦of_pure p⟧ = ⟦p⟧` (`Policy.map_snapshot`). By P3 the order of composition does not matter.
- **P5.** `accepted` is false, so `⟦when accepted T'⟧ = ∅`.
- **P6.** Under the condition, neither side reads anything the other writes, and they write disjoint cells. The two deltas are therefore independent and commute (D4, D5).
  - **Counterexample:** an LRU cache's access event and its eviction both touch `last_access`, so their order changes which key is evicted (`test/cache_tests.ml`).

**Failure propagation.** In `par` and `seq`, an error in any component, whether in a decision, a transition or a conflict, is the step's result, and no memory is proposed. Components run in order, so the first error is the first component's.

**Rejection is not failure.** A rejected decision is a successful step whose outcome has `accepted = false`. Its transition still runs, and the policy decides what a rejection means for memory: P5 gives "nothing".

### Randomness

| # | Law | Test |
|---|---|---|
| R1 | `Compose.check` rejects two components that draw from the same stream (`Shared_stream`) | `R1` |
| R2 | stream renaming preserves `≈𝒟`, not `≡` | `R2` |

**Why R1.** Equal stream, seed and candidate give equal draws. Two components drawing "independently" from one stream would in fact draw identical values. Renaming one stream restores independence (RNG4 in `test/random_tests.ml`). Within one component, reusing a stream is allowed: it is the way to use the *same* draw twice, for example in both branches of an `if_`.

## 6. What is not covered yet
- **Dynamic read and write sets.** The side conditions use static sets at cell-name granularity, so two writes to different entries of one table count as interfering.
- **Memory schemas:** typing which component owns which cell, versioning and migration.
- **Delayed feedback** tied to an earlier decision, and **several event kinds**.
- **Exact distributional reasoning:** for example, the probability that a randomized policy picks `x`. Today there are only samples.
