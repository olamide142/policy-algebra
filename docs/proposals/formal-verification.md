# Proposal: machine-checked verification of the policy algebra

Status: **accepted; M1–M3 done (2026-12-30), M4 done (2026-12-31, ADR [0025](../adr/0025-policy-formalization.md)).** The owner chose Lean 4 with Mathlib, `formal/` in this repository, a JSON library for the test harness only, and M1–M3 before the portable IR. See [ADR 0024](../adr/0024-formal-verification.md), [formal/README.md](../formal/README.md) and the [theorem ledger](../formal/ledger.md). The text below is the original proposal, kept as written.

## 1. Why now
The laws and analyses now carry hand-written proofs and proof sketches ([stateful-semantics.md](../stateful-semantics.md), [exact-arithmetic.md](../exact-arithmetic.md), [analysis.md](../analysis.md)), and were tested and mutation-tested. A portable IR, an optimizer and hardware lowering would *rely* on a few of them:
- the transition laws, which justify reordering;
- the soundness of the range analysis, which justifies eliding checks;
- the width theorem, which justifies narrow datapaths.

ADR 0020 requires those to have proofs, not sketches, before a compiler uses them. A proof assistant turns the sketches into checked proofs, and it makes the specification precise enough for a second implementation (the IR) to be held against it.

## 2. What would be proved, and what would not
**Proved, about a model in the proof assistant:**

| Milestone | Content | Source |
|---|---|---|
| M1 | Delta algebra D1–D5; transition laws T1–T8 under the lens laws (A1) as hypotheses; footprint lemmas L1–L2 | stateful-semantics §1–§5 |
| M2 | Expression semantics with errors and evaluation order; `mul_div` and its rounding modes; rational representability; laws FX2, Q0, Q3–Q5; the `Wide` bounds | exact-arithmetic §1–§2 |
| M3 | The interval domain (I1–I7, Q♯1–Q♯5); the soundness of the abstract semantics (S1), of refinement (S2) and of verdicts (V1); bit widths (W1) | analysis §3–§7 |
| M4 | Policy semantics and the composition laws P1–P7; the policy walk (S3); memory invariants (M1) | semantics.md, stateful-semantics §3–§5, analysis §5, §8 |

**Not proved:**
- that the OCaml code implements the model, unless code is extracted (§4);
- the adapter obligations: lens laws, deterministic getters, true contracts (A1–A6), which stay hypotheses;
- the statistical claims about randomness (ADR 0019), which stay in the ideal model;
- performance.

**Connecting the model and the code.** The model would be executable. A differential-testing harness would:
1. generate random expressions, policies and valuations in OCaml (the generators already exist);
2. run them through `Expr.eval`, `Eval` and `Analysis`;
3. check the results against the model's evaluator and abstract evaluator.

That makes the model the specification of record and the OCaml code an implementation tested against it, which is exactly the role the decimal oracle plays today for `Wide`.

## 3. Lean 4 or Coq (Rocq)

| | Lean 4 (+ Mathlib) | Coq / Rocq |
|---|---|---|
| Integer and rational arithmetic | `Int`, `Rat` and order lemmas in Mathlib; `omega`, `linarith`, `positivity`, `norm_num`, `decide` | `ZArith`, `QArith`; `lia`, `nia`, `field`; Flocq and Coq.Interval exist |
| Executable specifications | Native: the model compiles and runs, which suits the differential harness | `Compute` / `vm_compute`; extraction for speed |
| Extraction to OCaml | No | Yes, mature: verified OCaml components (for example the interval domain) could replace hand-written ones |
| Typed syntax (GADT-like) | Inductive families, dependent pattern matching | The same; Equations helps |
| Prior art | Growing (SampCert, Cedar's authorization semantics, which is close to this project) | Extensive (CompCert, Verasco abstract interpretation, Iris) |
| Toolchain | elan plus a pinned Lean; the Mathlib cache is several GB | opam (already used here) plus Coq/Rocq; packages via opam |
| Learning curve for this codebase | Functional-programming style close to OCaml | Tactic-heavy; the OCaml affinity helps with extraction |

**Recommendation: Lean 4 with Mathlib**, for the model, the proofs and the executable specification, plus the differential harness above.
- Its arithmetic automation fits M2–M3, which is mostly integer and rational inequalities.
- An executable model fits the "OCaml is the reference implementation" constraint: the code is held to the model by testing, and nothing is replaced.
- Cedar is a close precedent: authorization policies, a Lean model, and differential testing against a production implementation.

**When Coq would be better:** if the owner later wants *verified code* in the library, for example an extracted interval domain or evaluator. Coq's extraction to OCaml, opam integration and Verasco precedent then make it the natural choice. That would change OCaml's role from "reference" to "host of verified components", which is a larger decision.

## 4. Plan
1. **Setup.** A `formal/` directory with a Lean project pinned to a Lean and Mathlib release, outside the dune build. A `make formal` target. No change to the OCaml build.
2. **M1** first. It is small, self-contained and unblocks reordering in any future optimizer.
3. **The differential harness:** a JSON exchange format for expressions, valuations and results, used only for testing. It is *not* the portable IR. It may inform the IR later, and is deliberately kept separate until the IR's semantics are settled.
4. **M2, then M3:** what a compiler needs to elide checks and choose widths.
5. **M4** last.

**Rough effort** (an estimate, not a commitment):
- M1: one to two weeks;
- M2: two to three weeks;
- M3: three to five weeks;
- M4: three to five weeks.

The largest risks:
- faithfully encoding evaluation order and error precedence;
- the policy semantics of packing and ranking;
- keeping the model and the code in step as the language grows. The harness is the mitigation.

## 5. Decisions for the owner
1. Lean 4 (recommended) or Coq/Rocq.
2. Whether the formal model lives in this repository (`formal/`) or a sibling one.
3. Whether the differential harness may add a JSON library to the test dependencies.
4. Which milestone gates the portable IR. Suggested: M1–M3.
