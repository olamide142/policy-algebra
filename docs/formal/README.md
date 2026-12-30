# Formal verification

The `formal/` directory holds a Lean 4 model of the core semantics, with machine-checked proofs of the laws in [stateful-semantics.md](../stateful-semantics.md), [exact-arithmetic.md](../exact-arithmetic.md) and [analysis.md](../analysis.md). Decision record: [ADR 0024](../adr/0024-formal-verification.md). Plan: [proposals/formal-verification.md](../proposals/formal-verification.md).

| Milestone | Content | Status |
|---|---|---|
| M1 | Memory cells, deltas (D1–D5), transitions, footprint lemmas (L1–L2), transition laws (T1–T8), sequential composition and non-interference (P3) | **Machine-checked** |
| M2 | Checked integer arithmetic, rounding, fixed-point rescaling (FX2, FX3, law W corrected), exact rationals (Q0, Q3–Q5, C16), representability and failure | **Machine-checked** |
| M3 | Interval domain (I1–I7, Q♯1–Q♯5), soundness of the analysis (S1, S2), the proven-safe verdict relative to contracts (V1), bit widths (W1) | **Machine-checked** |
| M4 | Policy semantics, P1, P2, P4–P7, the policy walk (S3), memory invariants | Not started |

The portable IR is on hold until M1–M3 are reviewed.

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
  - `CheckAxioms.lean` walks **every** declaration of every `PolicyAlgebra.*` module (1664 at present) and fails if any depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` appears as the axiom `sorryAx`, and `native_decide` as `Lean.ofReduceBool`, so both fail the check.
  - It also names the 83 ledger theorems explicitly, so renaming or deleting one fails the build.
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
| A4 true contracts | `InEnv ρ E` and `Admissible contracts ρ`: the valuation satisfies the facts | S1, S2, V1, W1 |
| Table entries belong to their table | `Sys.EntryLoc`: `loc (entry T k) = T`. True by construction in OCaml (`Memory.entry_cell`) | L2, T5, T6, T8, P3 |
| Draws meet their contract | `Valuation.DrawOK`: a draw with bound `b > 0` lies in `[0, b)`. OCaml's `Value.uniform` guarantees this | S1, V1, W1 |
| Literals are 64-bit | `WFI`, `WFQ`, `WFB`. Always true in OCaml, where literals are `int64` | S1, S2, V1, W1 |

A5 (outputs not rescaled by `obs`) and A6 (seeds not adversarial) concern statistics and are not used.

## 6. Findings

Formalizing turned up the following. None changes the behaviour of the OCaml code.

1. **Law W, as stated, was false.** The claim "a sum of two 64-bit products is `< 2¹²⁷`" fails for four `min_int` factors, whose products sum to exactly `2¹²⁷` (`wide_cross_bound_unconditioned`). Every use in the code is a rational cross-product `n₁·d₂ ± n₂·d₁` with *positive denominators* `≤ max_int`, and under that condition the bound holds (`wide_cross_bound`). [exact-arithmetic.md](../exact-arithmetic.md) now states the condition.
2. **`update` has a precondition.** `Analysis.update` treats a fact with an empty range as "unreachable" even if the fact says the value may be missing. That would be unsound for such a fact. No caller produces one, because refinement only narrows features that an evaluation has read, which are then present. The Lean lemma `inEnv_update` makes the precondition explicit. [analysis.md](../analysis.md) records it.
3. Several of the documented laws are stronger in the model than stated:
   - D2 and T5 hold as equalities of delta lists, not only of their effects;
   - D5 is an equality of memories under A1.

## 7. Not covered

- The OCaml algorithms: wrapping 64-bit tests, `Wide`'s 128-bit arithmetic, gcd reduction and `div_round`. The model states what they compute, and the conformance tests and the decimal oracle test that they do.
- Policies (`Policy`, `Eval`, ranking, packing, aggregates), the policy walk (S3), witnesses and V2, memory invariants: these are M4.
- `Expr.uniform`'s hashing (`splitmix64`, `fnv1a`): draws are abstract, and only their range is assumed.
- Explanations, node locations and error message text.
- Performance.
