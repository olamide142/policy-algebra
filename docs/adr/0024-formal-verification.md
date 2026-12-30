# ADR 0024 — Formal verification in Lean 4

Status: accepted (2026-12-30)

## Context
The transition laws, the arithmetic laws and the soundness of the range analysis had hand-written proofs, sketches and tests ([proposals/formal-verification.md](../proposals/formal-verification.md)). A portable IR, an optimizer and hardware lowering would rely on them: on the transition laws to reorder, on S1 and V1 to elide checks, and on W1 to narrow datapaths. ADR 0020 requires proofs, not sketches, before a compiler uses a law.

The owner decided:
1. Lean 4 with Mathlib;
2. the formalization lives in this repository, under `formal/`;
3. a JSON library may be added for the conformance harness only;
4. milestones M1–M3 come before the portable IR.

## Decision
1. **A Lean 4 model** under `formal/`, built by Lake, outside the dune build.
   - Lean `v4.37.1` and Mathlib `v4.37.1` (commit `58f6e1ab…`) are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.
   - Each module imports only the Mathlib files it uses.
2. **The model is a specification, not the implementation.**
   - Integers are `ℤ` with a 64-bit range predicate. Rationals are Mathlib's `ℚ` with a representability predicate.
   - Expressions are three mutual inductive types. Transitions and components are parametric in the memory, the cells and the readers.
   - The OCaml code stays the reference implementation. Nothing is extracted, and nothing in OCaml changes.
3. **Assumptions are hypotheses, never axioms:**
   - A1 is `LensLaws`;
   - A2 is `Reader.Sound`;
   - A4 is `InEnv`/`Admissible`;
   - plus `EntryLoc`, `DrawOK` and literal well-formedness.

   A3 is built in, because readers and valuations are functions.
4. **No `sorry`, `admit` or `native_decide`.** An audit script fails the build if any declaration depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. It also names each ledger theorem, so a renamed or deleted theorem fails the check.
5. **Conformance tests connect code and model.**
   - An OCaml generator (`test/conformance/gen.ml`, using `yojson` as a test-only dependency) writes seeded cases with the OCaml results.
   - A Lean checker recomputes them with the model's definitions.
   - They compare arithmetic, rationals, rounding, expression evaluation, the analysis's checks, ranges and widths, and transitions.
6. **Evidence is labelled.** The ledger ([formal/ledger.md](../formal/ledger.md)) marks each law as one of: Proof (Lean), Counterexample (Lean), Definition, Sketch, Test, or Not formalized. Documents say "Proof (Lean)" only for machine-checked theorems.
7. **A separate CI workflow** (`.github/workflows/formal.yml`) builds the proofs, audits axioms and runs conformance on seeds 1–5.

## Consequences
- M1–M3 are machine-checked about the model: D1–D5, L1–L2, T1–T8, P3, the arithmetic laws, I1–I7, Q♯1–Q♯5, S1, S2, V1 and W1.
- The proofs hold for the OCaml code only as far as the conformance tests show agreement. That is tested, not proved, and the documents say so.
- Formalizing found that law W as stated was false. The corrected form, with positive denominators, is proved, and the counterexample is checked. It also found that `Analysis.update` has an implicit precondition, which all callers meet.
- Adding a language feature now means updating the Lean model, the correspondence table and the generator, or recording the gap in the ledger.
- The Mathlib cache is several gigabytes. CI caches it, and the OCaml workflow is unaffected.
- The portable IR stays on hold until M1–M3 are reviewed. M4 (policies, P1, P2, P4–P7, S3, memory invariants) is next on the formal side.
