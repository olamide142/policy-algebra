# Theorem ledger

Every law and counterexample in the repository's documents, with its formal statement and its status. Lean names are in `formal/PolicyAlgebra/`, in namespace `PolicyAlgebra` (with `Delta.` and `Ival.` sub-namespaces where noted). `scripts/CheckAxioms.lean` names each machine-checked theorem below and checks it uses only the standard axioms ([README.md §3](README.md)).

**Status:**
- **Proof (Lean):** machine-checked, about the Lean model, no `sorry`.
- **Counterexample (Lean):** a concrete instance, checked by Lean.
- **Definition:** holds by the way the model defines the operation; whether the OCaml code agrees is the conformance test's job.
- **Sketch:** a hand-written argument only.
- **Test:** checked on generated inputs only. "CT" is the cross-language conformance test ([conformance.md](conformance.md)); other test names are the OCaml suite's.
- **Not formalized:** outside M1–M3.

The hypotheses column lists the [assumptions](README.md#5-assumptions) each theorem needs. The model–code connection for every machine-checked row is CT, plus the OCaml tests named in the source document.

## M1: deltas, transitions, composition ([stateful-semantics.md](../stateful-semantics.md))

| Law | Lean | Hypotheses | Status |
|---|---|---|---|
| D1 `∅` unit for `⊎`, `▷` | `Delta.d1_union_left`, `d1_union_right`, `d1_override_left`, `d1_override_right` | — | Proof (Lean) |
| D2 `▷` associative | `Delta.d2` (equality of delta lists) | — | Proof (Lean) |
| D3 `⊎` associative, commutative where defined | `Delta.d3_assoc`, `Delta.d3_comm` (commutative up to `Equiv`, the same last write for every cell) | — | Proof (Lean) |
| D4 disjoint `⊎` = `▷` | `Delta.d4` | disjoint domains | Proof (Lean) |
| D5 `m ⊕ (δ₁ ▷ δ₂) = (m ⊕ δ₁) ⊕ δ₂` | `Delta.d5` (equality of memories) | A1 | Proof (Lean) |
| L1 read soundness | `l1` (mutual with `l1List`) | A1, A2 | Proof (Lean) |
| L2 write soundness | `l2` (mutual with `l2List`) | EntryLoc | Proof (Lean) |
| T1 units | `t1_all`, `t1_seq_left`, `t1_seq_right` | — | Proof (Lean) |
| T2 `seq` associative | `t2` | A1 | Proof (Lean) |
| T3 `all` flattening, ≈s | `t3` | — | Proof (Lean) |
| T4 `all` commutative, ≈s | `t4` | — | Proof (Lean) |
| T5 `seq a b = all [a; b]` | `t5` (equality of results, deltas included) | A1, A2 for `b`, EntryLoc, non-interference | Proof (Lean) |
| T6 `seq a b ≈s seq b a` | `t6` | A1, A2, EntryLoc, non-interference both ways | Proof (Lean) |
| T7 `when` over `all` | `t7` | `ts` nonempty | Proof (Lean) |
| T8 `when` over `seq` | `t8` | A1, A2 for the condition, EntryLoc, `disjoint(W(a), R(c))` | Proof (Lean) |
| C9 `seq` copies, `all` swaps | `Examples.c9_seq`, `c9_all`, `c9_interferes` | — | Counterexample (Lean) |
| C10 overwrite versus conflict | `Examples.c10_seq`, `c10_all` | — | Counterexample (Lean) |
| C11 `when` does not distribute over `seq` | `Examples.c11_guarded`, `c11_distributed` | — | Counterexample (Lean) |
| P3 `seq A B = par A B` | `p3`; writes stay in `W(T)`: `step_cells` | A1, A2 for `B`, EntryLoc, `Compose.non_interfering` | Proof (Lean) |
| P1, P2, P4–P7 | — | — | Not formalized (M4); Sketch/Proof by hand and Test as in the source |
| C12–C15, R1–R5, H1–H9 | — | — | Not formalized; Test as in the source |

## M2: arithmetic ([exact-arithmetic.md](../exact-arithmetic.md))

| Law | Lean | Hypotheses | Status |
|---|---|---|---|
| Checked operations: exact result, then a range check; zero divisor first | `compute`, `compute_eq`, `compute_fits` | operands fit | Definition + Proof (Lean); CT |
| W `Wide` bounds: a product `≤ 2¹²⁶` | `wide_mul_bound`, `wide_mul_den_bound` | operands fit | Proof (Lean) |
| W a cross-product sum `< 2¹²⁷` (**corrected**) | `wide_cross_bound` | denominators in `(0, max_int]` | Proof (Lean) |
| W as originally stated | `wide_cross_bound_unconditioned`: four `min_int` factors sum to exactly `2¹²⁷` | — | Counterexample (Lean) |
| FX1 `mul_div` is the exactly rounded quotient | `mulDiv` | — | Definition; CT; Test FX1 |
| FX2 `mul_div` refines multiply-then-divide | `fx2_floor`, `fx2_ceil` | — | Proof (Lean) |
| FX3 `mul_div` succeeds where multiply-then-divide overflows | `fx3` | — | Counterexample (Lean) |
| Rounding lies between `⌊q⌋` and `⌈q⌉`; monotone; exact on integers | `floor_le_roundQ`, `roundQ_le_ceil`, `roundQ_between`, `roundQ_mono`, `roundQ_intCast`, `roundQ_halfEven_examples` | — | Proof (Lean) |
| Boundary cases: `min_int / −1`, `x / 0`, `max + 1`, `min − 1`, `min × −1` | `div_min_int_neg_one`, `div_by_zero_first`, `add_max_one`, `sub_min_one`, `mul_min_neg_one` | — | Proof (Lean) |
| Q0 one representation per value | `q0`, `q_invariant` | — | Proof (Lean) |
| Q1–Q2 exact, failing only when the reduced result does not fit | `computeQ`, `lowest`, `lowest_ok` | — | Definition; CT; Test Q1, Q2 |
| Q3 `compare` is the order of ℚ, by cross-multiplication | `q3_lt`, `q3_le`, `q3_cross_fits` | — | Proof (Lean) |
| Q4 `round` never fails; between 0 and the numerator | `q4`, `q4_fits` | — | Proof (Lean) |
| Q5a commutativity, failures included | `q5a_add`, `q5a_mul` | — | Proof (Lean) |
| Q5b associativity, ≈s | `q5b_add`, `q5b_mul` | — | Proof (Lean) |
| C16 associativity is not `≡` | `c16` | — | Counterexample (Lean) |
| Representability: small numerator and denominator reduce to a representable value | `fitsQ_of_small`, `reduce_bounds`, `ratio_zero` | — | Proof (Lean) |
| RK0, RK1, C17, U3, DRF1, DRF2 | — | — | Not formalized; Test as in the source |

## M3: range analysis ([analysis.md](../analysis.md))

| Law | Lean | Hypotheses | Status |
|---|---|---|---|
| I1 join, meet | `Ival.mem_join_left/right`, `mem_meet`, `mem_of_meet` | — | Proof (Lean) |
| I2 `+`, `−` | `Ival.mem_add`, `mem_sub` (and `memQ_` versions over ℚ) | — | Proof (Lean) |
| I3 `×` | `Ival.mem_mul`, `memQ_mul` | — | Proof (Lean) |
| I4 `min`, `max` | `Ival.mem_min`, `mem_max` | — | Proof (Lean) |
| I5 division with rounding | `Ival.mem_div`, `mem_divQ` | divisor fits, nonzero | Proof (Lean) |
| I6 clip | `Ival.mem_clip`, `fits_of_within`, `not_fits_of_outside` | — | Proof (Lean) |
| I7 widths | `Ival.sfits_width_of_mem`, `sfits_mono` | — | Proof (Lean) |
| Q♯1 reduced numerator, denominator | `mem_reducedNum`, `mem_reducedDen`, `mem_symmetric` | — | Proof (Lean) |
| Q♯2 overflow condition is sufficient | `fitsQ_of_rationalCheck`, `rationalCheck_ne` | — | Proof (Lean) |
| Q♯3 division by zero iff `0 ∈ N₂` | case `div` of `ratOp_sound` | — | Proof (Lean) |
| Q♯4 rational comparisons | `cmpAbs_soundQ` | — | Proof (Lean) |
| Q♯5 rounding stays in `V` | `roundQ_between`, case `round` of `soundI` | — | Proof (Lean) |
| Checks: `Impossible` is never wrong | `overflowCheck_ne`, `zeroCheck_ne`, `nonnegCheck_ne` | — | Proof (Lean) |
| S1 soundness of expressions (both conclusions) | `soundI`, `soundB`, `soundQ`. Conclusion 2 is per failure kind: some check of the error's kind is not Impossible. The document states it per node. Per kind is what V1 needs; the per-node form is tested (AN-S) | A4 (`InEnv`), DrawOK, literals fit | Proof (Lean) |
| S2 refinement | `assumeSound` | A4, DrawOK, literals fit | Proof (Lean) |
| Features read are present | `depsI_ok`, `depsQ_ok`, `inEnv_present` | — | Proof (Lean) |
| S3 policies | — | — | Not formalized (M4); Sketch; Test AN-P |
| V1 proven safe, under contracts | `v1_safe`, `v1_safeB`, `v1_safeQ` | A4 (`Admissible contracts ρ`), DrawOK, literals fit | Proof (Lean), for expressions |
| V2 proven unsafe | — | — | Not formalized; by computation in OCaml; Test AN-W |
| W1 widths | `widthI`, `widthB`, `widthQ`, over the trace `traceI/B/Q` of every computed value, including exact intermediates before their overflow check | A4, DrawOK, literals fit | Proof (Lean), for expressions |
| L2 (limitation) `a − a` is flagged but never fails | `Examples.l2_flagged`, `l2_never_fails` | — | Counterexample (Lean) |
| A possibly missing feature is flagged, and fails when missing | `Examples.missing_flagged`, `missing_fails` | — | Proof (Lean) |
| L1, L3–L5 | — | — | Test as in the source |
| M1 memory invariants (`Analysis.transition`) | — | — | Not formalized (M4); Test AN18, AN19 |
| Implementation agrees with the model (eval, checks, result interval, width) | — | — | CT only |
