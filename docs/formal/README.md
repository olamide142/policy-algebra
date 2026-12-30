# Formal verification

The `formal/` directory holds a Lean 4 model of the core semantics, with machine-checked proofs of the laws in [stateful-semantics.md](../stateful-semantics.md), [exact-arithmetic.md](../exact-arithmetic.md) and [analysis.md](../analysis.md). Decision record: [ADR 0024](../adr/0024-formal-verification.md). Plan: [proposals/formal-verification.md](../proposals/formal-verification.md).

| Milestone | Content | Status |
|---|---|---|
| M1 | Memory cells, deltas (D1–D5), transitions, footprint lemmas (L1–L2), transition laws (T1–T8), sequential composition and non-interference (P3) | **Machine-checked** |
| M2 | Checked integer arithmetic, rounding, fixed-point rescaling (FX2, FX3, law W corrected), exact rationals (Q0, Q3–Q5, C16), representability and failure | **Machine-checked** |
| M3 | Interval domain (I1–I7, Q♯1–Q♯5), soundness of the analysis (S1, S2), the proven-safe verdict relative to contracts (V1), bit widths (W1) | **Machine-checked** |
| M4 | Typed policies and their semantics; the pure laws (A1, A2, F1, F2, R1, R2, IF1–IF3, PR1, PR2, G1, MR1, MR2, greedy feasibility); P1, P2, P4–P7 and P3 for composition trees; the policy walk (S3, V1 for policies); node-specific S1 (check elimination); witness correctness (V2); memory invariants across epochs; the random draw bit for bit | **Machine-checked** ([ADR 0025](../adr/0025-policy-formalization.md)) |

The portable IR is on hold; its proposal is [proposals/portable-ir.md](../proposals/portable-ir.md).

Other documents:
- [ledger.md](ledger.md): every law in the repository, its Lean statement and its status;
- [correspondence.md](correspondence.md): how the documents, the OCaml code and the Lean definitions map onto each other, and where they differ;
- [conformance.md](conformance.md): the cross-language tests.

## 1. What is verified, and what is tested

There are three kinds of evidence, and they are kept apart.

1. **Machine-checked (Lean).** A theorem about the *Lean model*, checked by Lean's kernel. These are the "Proof (Lean)" entries in the ledger.
2. **Conformance-tested.** On seeded, generated inputs, the *OCaml implementation* computes what the Lean model's definitions compute. This is a test. It connects the code to the model on the inputs tried, and on no others.
3. **Tested (OCaml).** The OCaml property tests, unit tests and oracle tests check the OCaml code directly ([development.md](../development.md)).

Nothing here proves that the OCaml code is correct. The OCaml library is a **tested executable implementation**. The Lean development is a **verified mathematical model**. A law that is machine-checked holds for the OCaml code only insofar as the code agrees with the model, and that agreement is tested (2), not proved.

## 2. Versions

| Component | Version | Pinned in |
|---|---|---|
| Lean | `leanprover/lean4:v4.37.1` | `formal/lean-toolchain` |
| Mathlib | `v4.37.1`, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` | `formal/lakefile.toml` (`rev`) and `formal/lake-manifest.json` |
| elan | any; it reads `lean-toolchain` | — |
| OCaml generator | the repository's OCaml toolchain; `yojson` (test-only) | `dune-project` |

## 3. Commands

All from the repository root. elan must be on `PATH`, for example `export PATH=$HOME/.elan/bin:$PATH`.

```sh
make -C formal cache        # download Mathlib's prebuilt files (once; several GB)
make -C formal              # build every proof, audit axioms, scan for sorry
make -C formal conformance SEED=7 COUNT=2000   # one seed
make -C formal sweep SEEDS="1 2 3 4 5" COUNT=2000
```

- `make -C formal` runs `lake build`, then `scripts/CheckAxioms.lean`, then a textual scan.
  - `CheckAxioms.lean` walks **every** declaration of every `PolicyAlgebra.*` module (3070 at present) and fails if any depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` appears as the axiom `sorryAx`, and `native_decide` as `Lean.ofReduceBool`, so both fail the check.
  - It also names the 144 ledger theorems explicitly, so renaming or deleting one fails the build.
  - The textual scan fails on any `sorry`, `admit` or `native_decide` in the sources.
- CI: `.github/workflows/formal.yml`, separate from the OCaml workflow. It runs the proofs and then conformance on seeds 1–5.

Building from a cold cache on a slow disk takes several minutes, because loading Mathlib dominates. Each module imports only the Mathlib files it needs.

## 4. Trusted base

A machine-checked theorem is only as good as what it trusts:

- **Lean's kernel** (v4.37.1) and the three standard axioms above. No other axioms are declared anywhere in `formal/`.
- **Mathlib's definitions** that the model uses: `ℤ`, `ℚ` (with its lowest-terms invariant), `Int.floor` / `Int.ceil`, `List`, `Except`. Mathlib's *proofs* are checked by the kernel too.
- **The statements.** A proof shows that a statement holds. A human has to check that the statement says what the document says. [ledger.md](ledger.md) quotes the hypotheses of each theorem for this reason, and [correspondence.md](correspondence.md) maps the definitions.
- **The audit script** (`scripts/CheckAxioms.lean`) and Lean's `collectAxioms`, which it calls.

For the conformance tests, also:
- the OCaml compiler and runtime, and `yojson`;
- the generator's encoding of OCaml values and the checker's decoding (`test/conformance/gen.ml`, `formal/scripts/Conformance.lean`);
- Lean's interpreter, which runs the model's definitions (this is *execution*, not kernel checking).

## 5. Assumptions

Every assumption is a **hypothesis** of the theorems that need it, never an axiom. The numbering follows the assumption ledger of [stateful-semantics.md §7](../stateful-semantics.md).

| Assumption | In Lean | Used by |
|---|---|---|
| A1 lens laws | `LensLaws L` (`get_set`, `get_set_other`, `set_set`, `set_comm`) | D5, L1, T2, T5, T6, T8, P3 |
| A2 true read classifications | `Reader.Sound`, `AllSound`, `Component.Sound`: a reader's result depends only on the memory its footprint names | L1, T5, T6, T8, P3 |
| A3 deterministic getters | Built in: readers and valuations are functions | everything |
| A4 true contracts | `InEnv ρ E` and `Admissible contracts ρ`: the valuation satisfies the facts | S1, S2, S3, V1, V2, W1, node-specific S1 |
| Table entries belong to their table | `Sys.EntryLoc`: `loc (entry T k) = T`. True by construction in OCaml (`Memory.entry_cell`) | L2, T5, T6, T8, P3 |
| Draws meet their contract | `Valuation.DrawOK`: a draw with bound `b > 0` lies in `[0, b)`. OCaml's `Value.uniform` guarantees this | S1, V1, W1 |
| Literals are 64-bit | `WFI`, `WFQ`, `WFB`. Always true in OCaml, where literals are `int64` | S1, S2, V1, W1 |
| Well-formed policies | `Pol.WF`: `take` counts non-negative, a packing has at least one resource and distinct names, literals 64-bit. `Check.policy` enforces these in OCaml | S3, V1 for policies, `run_error_isEval` |
| A7 context consistency | `Reach`: each `if_` condition has the same value under a candidate's valuation as under the snapshot's. In OCaml a context expression reads only the snapshot (`scope`) | S3, V1 for policies |
| Candidate bound for sums | `Bounded n x` when `max_candidates = some n` | S3, V1 for policies |
| Some admissible valuation exists | `Admissible contracts ρ₀` | V2 |
| Per-cell invariant conditions | `TrInv`, `TrInvC`: each write site writes a value satisfying the invariant whenever the memory it reads does; the initial memory satisfies it | memory invariants |

A5 (outputs not rescaled by `obs`) and A6 (seeds not adversarial) concern statistics and are not used.

## 6. Findings

Formalizing turned up the following. Findings 1–3 change no OCaml behaviour; finding 4 changed the analysis's verdicts.

1. **Law W, as stated, was false.** The claim "a sum of two 64-bit products is `< 2¹²⁷`" fails for four `min_int` factors, whose products sum to exactly `2¹²⁷` (`wide_cross_bound_unconditioned`). Every use in the code is a rational cross-product `n₁·d₂ ± n₂·d₁` with *positive denominators* `≤ max_int`, and under that condition the bound holds (`wide_cross_bound`). [exact-arithmetic.md](../exact-arithmetic.md) now states the condition.
2. **`update` had a precondition** (M3). `Analysis.update` treated a fact with an empty range as "unreachable" even if the fact said the value may be missing. No caller produced one, but the soundness relied on that discipline. In M4 the invariant moved into `update` itself (unreachable only if the range is empty and the value cannot be missing), in OCaml and in Lean, and `inEnv_update` lost its side condition.
4. **The policy walk was unsound** (M4, counterexample C18). Context expressions were analysed under the environment refined by earlier filters, so `filter (cap ≤ 10) >>> compute (cap + (max_int − 10))` was Proven safe and overflows when no candidate passes. The OCaml analysis now keeps a candidate environment and a context environment ([ADR 0025](../adr/0025-policy-formalization.md)). This changed OCaml verdicts (some Proven safe become Inconclusive); it did not change evaluation.
3. Several of the documented laws are stronger in the model than stated:
   - D2 and T5 hold as equalities of delta lists, not only of their effects;
   - D5 is an equality of memories under A1.

## 7. Not covered

- The OCaml algorithms: wrapping 64-bit tests, `Wide`'s 128-bit arithmetic, gcd reduction and `div_round`. The model states what they compute, and the conformance tests and the decimal oracle test that they do.
- W1 for policies (rank-key cross-products, implicit sums).
- How the witness search chooses values, and that it omits only unread features (Sketch; Test AN-W).
- The OCaml transition walk of `Analysis.transition` (how it threads facts through `seq` and `all`); only the per-write check and preservation are proved.
- Inside expressions, draws stay abstract (`Valuation.draw` with `DrawOK`); the concrete draw is modelled separately (`Random.lean`) and compared bit for bit. Its uniformity is statistical and not proved.
- R1–R5, H1–H9 and C12–C15 of the stateful document.
- Explanations, node locations and error message text.
- Performance.
