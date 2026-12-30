# Stateful policy algebra: formal semantics

This document gives the meaning of stateful policies, their memory updates and their composition, and states the laws that hold between them. The pure algebra ([semantics.md](semantics.md), [algebra-laws.md](algebra-laws.md)) is a subset and is unchanged: a stateful policy's *decision* is an ordinary pure policy over an environment, so every pure law applies to it as before.

Implementation: `lib/cell.ml` (identities, footprints), `lib/memory.ml` (schemas), `lib/transition.ml` (deltas), `lib/stateful.ml` (one policy), `lib/compose.ml` (composition). Tests: `test/stateful_laws.ml` (T1–T8, P1–P7, C9–C11, R1–R2), `test/hardening_tests.ml` (H1–H9, C15, R3–R5), plus `test/stateful_tests.ml`, `test/cache_tests.ml` and `test/random_tests.ml`. Decision records: ADR [0012](adr/0012-stateful-composition.md) (composition), [0015](adr/0015-checked-execution.md) (checked execution), [0016](adr/0016-memory-identity.md) (identity), [0017](adr/0017-dependency-classification.md) (dependencies), [0018](adr/0018-units-across-steps.md) (units), [0019](adr/0019-stochastic-semantics.md) (randomness), [0020](adr/0020-evidence-and-assumptions.md) (evidence).

**Machine-checked (ADR [0024](adr/0024-formal-verification.md), [0025](adr/0025-policy-formalization.md)).** D1–D5, L1–L2, T1–T8 and P1–P7 are proved in Lean about a model of this section (`formal/PolicyAlgebra/Memory.lean`, `Transition.lean`, `TransitionLaws.lean`, `Compose.lean`, `Stateful.lean`), with A1 and A2 as hypotheses, and so is the preservation of memory invariants across epochs (`Invariants.lean`). "Proof (Lean)" below marks them. They hold for the OCaml code as far as the conformance tests show that it agrees with the model: that is tested, not proved. See [formal/ledger.md](formal/ledger.md).

## 0. Kinds of evidence

Every claim below is labelled with the evidence for it ([ADR 0020](adr/0020-evidence-and-assumptions.md)):

| Label | Meaning |
|---|---|
| **Proof** | A complete pen-and-paper argument from the definitions in this document and the named assumptions. Written by hand; **not machine-checked**. No part of this project has been formally verified with a proof assistant. |
| **Sketch** | A proof sketch: the main argument, with routine cases (for example, error propagation through every constructor) left out. |
| **Test** | An executable property test (QCheck, random inputs; run with several seeds before each commit) or a unit test. Evidence, not proof. |
| **Assumption** | Not established here: an adapter contract or a modelling assumption, listed in §7. |

All proofs are about the **mathematical model** in this document. That the OCaml code in `lib/` implements the model is supported by tests (the model's laws are tested against the code), not proved.

## 1. Memory, cells and deltas

**Schemas, locations and cells** ([ADR 0016](adr/0016-memory-identity.md)). Memory `m ∈ M` is the adapter's own type, observed only through declared cells.
- Declarations live in a *schema*. Schemas are generative (`Memory.schema`), and a schema refuses a second declaration of a name, of either kind.
- A *location* is `(schema, kind, name)` with `kind ∈ {register, table}`.
- A *cell* is a register location `r`, or an entry `(T, k)` of a table location `T` with candidate key `k`.
- Identity is structural equality on these tuples (`Cell.equal`). Printed forms such as `s.t[x]` are for display only: a register named `t[x]` and entry `x` of table `t` print alike and are different cells (H1).

**Lens laws** (Assumption A1). For cells `c ≠ c'`:

```text
get (set m c v) c  = v              (read what you wrote)
get (set m c v) c' = get m c'       (writing one cell leaves the others alone)
set (set m c v) c v' = set m c v'   (the last write wins, as observed by gets)
```

**Deltas.** A delta `δ` is a finite partial map from cells to values, written as the list of its writes.
- `m ⊕ δ`: apply every write. By A1, writes to *distinct* cells commute, so `⊕` is well defined.
- `δ₁ ⊎ δ₂`: disjoint union, defined iff `dom δ₁ ∩ dom δ₂ = ∅`. Otherwise it is `Conflicting_write(c)` for the first cell `c` of `δ₂` in `dom δ₁`.
- `δ₁ ▷ δ₂`: override. It contains `δ₂`'s writes, plus `δ₁`'s writes outside `dom δ₂`.

**Facts.**

| # | Fact | Evidence |
|---|---|---|
| D1 | `∅` is a unit for `⊎` and `▷` | Proof (definitions); Proof (Lean) `Delta.d1_*` |
| D2 | `▷` is associative | Proof (definitions); Proof (Lean) `Delta.d2` |
| D3 | `⊎` is associative and commutative where defined; which conflict is reported depends on the order | Proof (definitions); Proof (Lean) `Delta.d3_assoc`, `d3_comm` |
| D4 | `dom δ₁ ∩ dom δ₂ = ∅ ⇒ δ₁ ⊎ δ₂ = δ₁ ▷ δ₂` | Proof (definitions); Proof (Lean) `Delta.d4` |
| D5 | `m ⊕ (δ₁ ▷ δ₂) = (m ⊕ δ₁) ⊕ δ₂`, as observed by gets of declared cells | Proof from A1; Proof (Lean) `Delta.d5` |

## 2. Transitions

An environment is `e = (s, m, o)`: snapshot, memory and outcome. A transition `t` denotes `⟦t⟧(e) ∈ Err + Δ`. Expressions `E` are those of [semantics.md](semantics.md).

```text
⟦set r E⟧(e)          = { r ↦ E(e) }
⟦set_each T E⟧(e)     = { (T, x) ↦ E(e, x) | x ∈ selected(o) }    (IDs distinct)
⟦when C t⟧(e)         = if C(e) then ⟦t⟧(e) else ∅
⟦all [t₁ … tₙ]⟧(e)    = ⟦t₁⟧(e) ⊎ … ⊎ ⟦tₙ⟧(e)                      (left to right)
⟦seq t₁ t₂⟧(e)        = δ₁ ▷ ⟦t₂⟧(e[m := m ⊕ δ₁])   where δ₁ = ⟦t₁⟧(e)
unchanged             = all []  = ∅
```

**Errors and atomicity.**
- Right-hand sides and conditions are evaluated left to right, and the first error is the result.
- In `all`, every part is evaluated first and the unions are taken afterwards, so evaluation errors take precedence over conflicts.
- An error yields no delta, so a failing transition writes nothing.
- `apply e t = m ⊕ ⟦t⟧(e)`. It is defined only for checked transitions ([ADR 0015](adr/0015-checked-execution.md)).

**Footprints** ([ADR 0017](adr/0017-dependency-classification.md)). Every feature carries a classification of what it reads: `Anything` (the default), `Domain` (the domain snapshot only), `Memory l` (one location) or `Outcome f` (one outcome field).
- The read footprint `R(t)` is `Unbounded` if `t` reads any `Anything` feature, and otherwise `Within L`, where `L` is the set of locations of the `Memory l` features.
- The write footprint `W(t)` is the set of locations of `t`'s `set` and `set_each` nodes; it is always known.
- `disjoint(F, G)` is false whenever either side is `Unbounded`.

| # | Lemma | Evidence |
|---|---|---|
| L1 | **Read soundness.** If every feature's classification is true (A2), `R(E) = Within L`, and `m`, `m'` agree on every cell of every location in `L`, then `E(s, m, o) = E(s, m', o)`, errors included. The same holds for transitions: `⟦t⟧(s, m, o) = ⟦t⟧(s, m', o)` when `m`, `m'` agree on `R(t)`. | Proof by induction on `E` (and `t`): a `Memory l` feature reads only cells of `l`; `Domain` and `Outcome` features read no memory; `Anything` makes `R` unbounded, excluded by hypothesis. Uses A2. Proof (Lean) `l1`, for transitions over readers (expressions abstracted; A2 is `Reader.Sound`). |
| L2 | **Write soundness.** `dom ⟦t⟧(e) ⊆ cells(W(t))`. | Proof by induction on `t`: only `set` and `set_each` produce writes, to their own location. Proof (Lean) `l2`. |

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

`R(A) = R(D) ∪ R(T) ∪ R(E)` and `W(A) = W(T) ∪ W(E)`. `Stateful.check` validates, among other things, that `D` reads no outcome feature, that only library features use the reserved namespaces, and that output units agree (§3.1).

**Composition** (`Compose`; executed only after `Compose.check`):

```text
step_{par A B}(s, X, m) = ((y_A, y_B), δ_A ⊎ δ_B)
       where (y_A, δ_A) = step_A(s, X, m),  (y_B, δ_B) = step_B(s, X, m)
step_{seq A B}(s, X, m) = ((y_A, y_B), δ_A ▷ δ_B)
       where (y_A, δ_A) = step_A(s, X, m),  (y_B, δ_B) = step_B(s, X, m ⊕ δ_A)
```

Components are evaluated in order, and the first error is the result. `react` combines components' event deltas in the same way.

### 3.1 Units across steps ([ADR 0018](adr/0018-units-across-steps.md))
- A numeric decision has an output unit (`Check.output_measure`): `compute e` has `e`'s unit, a bare literal is dimensionless, an aggregate has its aggregate's unit, `p >>> q` has `q`'s, and `if_ c p q` has its branches' common unit.
- `Check.policy` rejects `if_` branches with different output units.
- `Stateful.check` rejects any `Env.output ~measure` read whose declared unit is not the decision's output unit, including when the decision has none (`Output_unit_mismatch`).
- Memory writes already had to match their cell's unit, and memory reads carry it, so a unit is preserved along decision → outcome → transition → memory → next decision.
- **Not checked:** `obs` is adapter code. A summarizer that rescales the number (for example, `fun n -> Outcome.of_number (n * 1000)`) relabels it without the type system or the checks seeing it (Assumption A5).

## 4. Equivalence

As in [algebra-laws.md](algebra-laws.md):
- `≡` compares results exactly, errors included.
- `≈s` compares success, and values where both succeed. It is an equivalence and a congruence.

For stateful policies, the result of a step is the decision together with the proposed memory. For randomized policies, `≡` means equality for every seed; the distributional notions are in [randomness.md](randomness.md).

## 5. Laws

Unless noted, every law assumes A1 (lens laws) and A3 (deterministic getters). Laws whose condition uses footprints also assume A2 (true classifications). "Test" names the property in `test/stateful_laws.ml`.

### Transitions

| # | Law | Relation | Condition | Evidence |
|---|---|---|---|---|
| T1 | `all [t] = t`, `seq unchanged t = t = seq t unchanged` | ≡ | none | Proof; Proof (Lean) `t1_*`; Test T1 |
| T2 | `seq (seq a b) c = seq a (seq b c)` | ≡ | none | Proof (D2, D5); Proof (Lean) `t2`; Test T2 |
| T3 | `all [all [a; b]; c] = all [a; b; c] = all [a; all [b; c]]` | ≈s, equal values | none | Proof (D3); Proof (Lean) `t3`; Test T3 |
| T4 | `all [a; b] = all [b; a]` | ≈s, equal values | none | Proof (D3); Proof (Lean) `t4`; Test T4 |
| T5 | `seq a b = all [a; b]` | ≡ | `disjoint(W(a), R(b) ∪ W(b))` | Proof (L1, L2, D4); Proof (Lean) `t5`; Test T5 |
| T6 | `seq a b = seq b a` | ≈s | T5's condition both ways | Proof (T5, T4); Proof (Lean) `t6`; Test T6 |
| T7 | `when c (all ts) = all (map (when c) ts)` | ≡ | `ts` nonempty | Proof; Proof (Lean) `t7`; Test T7 |
| T8 | `when c (seq a b) = seq (when c a) (when c b)` | ≡ | `disjoint(W(a), R(c))` | Proof (L1); Proof (Lean) `t8`; Test T8 |

**Proofs.**
- **T1.** `⟦all [t]⟧ = ∅ ⊎ ⟦t⟧ = ⟦t⟧` (D1). `⟦seq unchanged t⟧(e) = ∅ ▷ ⟦t⟧(e[m := m ⊕ ∅]) = ⟦t⟧(e)`, and symmetrically for `seq t unchanged`.
- **T2.** Let `δa = ⟦a⟧(e)`, `δb = ⟦b⟧(e[m ⊕ δa])` and `δc = ⟦c⟧(e[m ⊕ δa ⊕ δb])`.
  - The left side computes `(δa ▷ δb) ▷ δc`, reading `c` at `m ⊕ (δa ▷ δb)`, which equals `(m ⊕ δa) ⊕ δb` on every declared cell by D5.
  - The right side computes `δa ▷ (δb ▷ δc)` with the same reads.
  - The two are equal by D2. Both sides evaluate `a`, then `b`, then `c`, so errors coincide.
- **T3, T4.** The parts read the same environment, so their deltas are equal on both sides, and the union is the same where defined (D3). Both sides fail exactly when a part fails or two parts share a cell. Which error is *reported* can differ, hence `≈s`.
- **T5.**
  - `disjoint(W(a), R(b))` holds, so `R(b)` is bounded. By L2, `m ⊕ δa` agrees with `m` on `R(b)`, so by L1 `⟦b⟧` is the same at both memories, errors included.
  - `disjoint(W(a), W(b))` and L2 give `dom δa ∩ dom δb = ∅`, so `⊎ = ▷` (D4).
  - Both sides evaluate `a` and then `b`.
- **T6.** T5 in both directions and T4.
- **T7.** On both sides `c` is evaluated first, against the same environment. If it fails, both fail with that error; if it is false, both give `∅`; if it is true, both give `⊎ ⟦tᵢ⟧`.
- **T8.** The second `when` evaluates `c` at `m ⊕ δa`, which agrees with `m` on `R(c)` by L2 and the condition. By L1 the condition takes the same value, so both branches are decided alike.

**Counterexamples** (Test, `test/stateful_laws.ml`):
- **C9.** `seq (a := b) (b := a)` copies, while `all [a := b; b := a]` swaps.
- **C10.** `seq (a := 1) (a := 2)` gives `a = 2`; `all [a := 1; a := 2]` is `Conflicting_write a`.
- **C11.** `when (a < 2) (seq (a := 5) (b := 9))` writes `b`; the distributed form does not.

C9–C11 are also checked in Lean on a concrete two-register memory (`Examples.c9_*`, `c10_*`, `c11_*`).

### Policies

| # | Law | Relation | Condition | Evidence |
|---|---|---|---|---|
| P1 | `par A B = swap ∘ par B A` | ≈s | none | Proof (Lean) `p1` (D3); Test P1 |
| P2 | `seq` associative up to re-pairing; `par` likewise | ≡ (`seq`), ≈s (`par`) | none (A1 for `seq`) | Proof (Lean) `p2_seq` (D2, D5), `p2_par` (the same delta; which conflict is reported can differ); Test P2 |
| P3 | `seq A B = par A B` | ≡ | `Compose.non_interfering A B` (`disjoint(W(A), R(B) ∪ W(B))`) | Proof (L1 on `B`'s decision and transitions, L2, D4); Proof (Lean) `p3`, and `p3C` for composition trees; Test P3 |
| P4 | `of_pure p` has `R = W = ∅`; in `par` with `B`, its output is `⟦p⟧` and the memory is `B`'s | ≡ | none | Proof (Lean) `p4_footprint`, `p4`, for an atom whose decision ignores memory and whose transitions are `all []`. That `of_pure` builds such an atom (every feature read through `Env.lift`, classified `Domain`) is by construction in OCaml; Test P4, H8 |
| P5 | if `T = when accepted T'` and the decision rejects, the step proposes `m` unchanged | ≡ | none | Proof (Lean) `p5` (the step succeeds with the empty delta); Test P5 |
| P6 | `step` then `react` = `react` then `step` | ≈s | `disjoint(W(E), R(D) ∪ R(T) ∪ W(T))` and `disjoint(W(T), R(E))` | Proof (Lean) `p6` (A1, A2, EntryLoc; equal decisions, memories equal on every cell); Test P6 |
| P7 | `Compose.seq_to_par c ≡ c` | ≡ | none (the rewrite applies P3 only where its condition holds) | Proof (Lean) `p7` (A1, A2 for every atom, EntryLoc), with `seqToPar_foot`; Test P7, H5, H6 |

**P3 in detail.**
- `B`'s decision `D_B` is evaluated at `(s, m ⊕ δ_A)` under `seq` and at `(s, m)` under `par`. These agree on `R(D_B) ⊆ R(B)`: the condition gives `R(B)` bounded and disjoint from `W(A) ⊇ dom δ_A` (L2). By L1 the decisions are equal, errors included.
- The same argument applies to `T_B`, which also sees the same outcome.
- `δ_A`, `δ_B` are disjoint, so `▷ = ⊎` (D4).

**Unknown dependencies block P3.** If `B` reads an unclassified getter over the environment, `R(B) = Unbounded`, `non_interfering` is false, and `seq_to_par` keeps `seq`. H5 shows the rewrite would have been wrong: `B`'s getter reads `env.memory` directly and sees `A`'s write only under `seq`.

**Failure propagation.** In `par` and `seq`, an error in any component, whether in a decision, a transition or a conflict, is the step's result, and no memory is proposed. Components run in order, so the first error is the first component's.

**Rejection is not failure.** A rejected decision is a successful step whose outcome has `accepted = false`. Its transition still runs, and the policy decides what a rejection means for memory: P5 gives "nothing".

### Memory invariants

A per-cell invariant `Inv c v` (for example, "the counter lies in its contract's range") holds of a memory when every cell satisfies it.

| # | Claim | Condition | Evidence |
|---|---|---|---|
| M1a | Committing a delta whose writes all satisfy `Inv` preserves it | A1 | Proof (Lean) `apply_holds` |
| M1b | A transition run on an invariant memory proposes such a delta | each write site writes a value satisfying `Inv` whenever the memory it reads satisfies it (`TrInv`); for `seq`, the second part reads the memory the first proposed, which is invariant by M1a | Proof (Lean) `delta_good` |
| M1c | Steps, `par`/`seq` compositions and event transitions likewise | `TrInv` for every decision and event transition | Proof (Lean) `step_good`, `stepC_good`, `reactC_good` |
| M1d | Across epochs: every memory a run commits is invariant, and a failed epoch commits nothing | the initial memory is invariant; M1c's condition | Proof (Lean) `runEpochs_holds`, `runEpochs_error` |
| M1e | Relational invariants are not compositional: `all [x := y, y := x]` breaks `x ≤ y`, though each part keeps it | — | Counterexample (Lean) `rel_counterexample` |

The range analysis supplies `TrInv` write by write ([analysis.md](analysis.md) §8, `write_in_range`).

### Rewrites and arbitrary getters

| # | Claim | Evidence |
|---|---|---|
| RW1 | Every rewrite in `Rewrite` other than `fuse_filters` preserves the exact sequence of feature reads (same feature, same candidate, same order). It is therefore sound for any getter, including impure ones, and needs neither A2 nor A3. | Sketch (each rewrite removes only literals, re-associates, or replaces `rank >>> take 1` by `best`, which reads keys in the same order); Test H9 |
| RW2 | `fuse_filters` interleaves the two predicates' reads. It is applied only when every fused feature is declared `Pure`. | Test C15 (an effectful counter observes fusion; fusion is blocked) |

### Randomness

| # | Claim | Evidence |
|---|---|---|
| R1 | `Compose.check` rejects two components naming the same stream | Test R1 |
| R2 | Stream renaming preserves equality in distribution (in the ideal model), not `≡` | Test R2 (exhibits a separating seed); see [randomness.md](randomness.md) |
| R3 | Draws follow the bit-level specification exactly (replay) | Test R3, against an independent implementation |
| R4 | Different stream names do not make draws independent across seeds: `(seed ⊕ h(s₁) ⊕ h(s₂), s₂)` draws exactly what `(seed, s₁)` draws | Proof (the key depends on `seed ⊕ h(stream)` only); Test R4 |
| R5 | One stream drawn twice in one component is perfectly correlated | Proof; Test R5 |

## 6. Adversarial counterexamples for identity and analysis

| # | What it breaks | Evidence |
|---|---|---|
| H1 | String identities: register `t[x]` and entry `x` of `t` print as `s.t[x]`; with names as identities, writing both in one `all` would be a false `Conflicting_write`. Structured cells make them distinct. | Test |
| H2 | Name-only identities: register `a` in two schemas are distinct cells. Two distinct schemas with one name in a policy are rejected (`Schema_conflict`). | Test |
| H3 | Duplicate declarations: a schema refuses a name twice; schema names may not contain `.`, so `schema.name` determines the declaration. | Test |
| H4 | Structural identity and a total order, on random names that include `[`, `]` and `.`. | Test (property) |
| H7 | A user feature in namespace `memory` would make namespace-based analyses trust it. Only library-classified features may use reserved namespaces (`Reserved_namespace`). | Test |
| U2 | A dimensionless `compute 42` read back as power; a non-numeric decision read as power; `if_` branches in different units: all rejected. | Test (`test/numeric_tests.ml`) |

## 7. Assumption ledger

Where each guarantee comes from. "Types" means OCaml rejects violations at compile time (`test/compile_fail/`); "validation" means a `check` function rejects them before execution; "run time" means a typed error during evaluation; "audit" means a debug-mode check that can detect, never prove; "external" means it is the adapter's obligation.

| Guarantee | Types | Validation | Run time | Audit | External |
|---|---|---|---|---|---|
| Execution only after validation (policies, stateful policies, transitions, compositions) | ✓ abstract `checked` types; compile-fail `transition_unchecked`, `compose_unchecked` | | | | |
| A register's new value is the same for all candidates | ✓ context expressions (compile-fail `set_from_candidate`) | | | | |
| Cell identity | ✓ structural `Cell.t` | ✓ `Schema_conflict` | ✓ duplicate declaration raises at definition | | |
| Distinct candidate identities | ✓ abstract `Candidate_set` | | ✓ `Duplicate_id` at construction | | |
| Units of operands, memory writes, numeric outputs | | ✓ `Unit_mismatch`, `Output_unit_mismatch` | | | |
| Decision does not read the outcome | | ✓ `Outcome_read_in_decision` | | | |
| Reserved namespaces only for library features | | ✓ `Reserved_namespace` | | | |
| Shared stream names across components | | ✓ `Shared_stream` | | | |
| Overflow, division by zero, missing values | | ✓ optional: `Analysis` proves absence under contracts (ADR 0023) | ✓ typed errors, always | | |
| Single write per cell in a simultaneous step | | | ✓ `Conflicting_write` | | |
| **A1** lens laws; setters do not mutate | | | | ✓ `Audit.lenses` | ✓ |
| **A2** classifications are true | default `Anything` / `Unknown_effects` is true for every getter; library features true by construction | | | | ✓ for `~purity:Pure` and `Feature.Unsafe` |
| **A3** getters are deterministic functions of their inputs | | ✓ `Volatile_feature` (registry, optional) | | ✓ `Audit` double evaluation | ✓ |
| **A4** contracts (missingness, ranges, freshness) | | ✓ registry checks | ✓ `Stale_feature` | ✓ `Audit` | ✓ |
| **A5** `obs` does not rescale numeric outputs | | | | | ✓ |
| **A6** seeds of different components are not adversarially related | | | | | ✓ (R4) |
| Model ↔ code correspondence | | | | | tested, not proved |

## 8. What is not covered yet
- **Dynamic read and write sets.** The side conditions use static footprints at location granularity, so two writes to different entries of one table count as interfering.
- **Schema versioning and migration.**
- **Delayed feedback** tied to an earlier decision, and **several event kinds**.
- **Exact distributional reasoning:** see [randomness.md](randomness.md).
- **Typed stateful pipelines:** being investigated in [pipelines.md](pipelines.md) (ADR 0021, experimental).
- **Machine-checked proofs** of R1–R5, H1–H9, C12–C15 and RW1–RW2. §1–§5's transition, composition and policy laws are machine-checked about the Lean model ([formal/ledger.md](formal/ledger.md)); that the OCaml code agrees with the model is conformance-tested, not proved.
