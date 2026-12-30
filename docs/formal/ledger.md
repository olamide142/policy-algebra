# Theorem ledger

Every law and counterexample in the repository's documents, with its formal statement and its status. Lean names are in `formal/PolicyAlgebra/`, in namespace `PolicyAlgebra` (with `Delta.` and `Ival.` sub-namespaces where noted). `scripts/CheckAxioms.lean` names each machine-checked theorem below and checks it uses only the standard axioms ([README.md §3](README.md)).

**Status:**
- **Proof (Lean):** machine-checked, about the Lean model, no `sorry`.
- **Counterexample (Lean):** a concrete instance, checked by Lean.
- **Definition:** holds by the way the model defines the operation; whether the OCaml code agrees is the conformance test's job.
- **Sketch:** a hand-written argument only.
- **Test:** checked on generated inputs only. "CT" is the cross-language conformance test ([conformance.md](conformance.md)); other test names are the OCaml suite's.
- **Not formalized:** outside M1–M4.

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
| P3 `seq A B = par A B` | `p3` (two components); for composition trees `p3C`, with `stepC_agree` (L1 for trees) and `stepC_cells` (L2 for trees); writes stay in `W(T)`: `step_cells` | A1, A2 for `B`, EntryLoc, `Compose.non_interfering` | Proof (Lean) |
| C12–C15, R1–R5, H1–H9 | — | — | Not formalized; Test as in the source |

P1, P2 and P4–P7 are in the M4 section below.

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
| S1 soundness of expressions (both conclusions) | `soundI`, `soundB`, `soundQ`. Conclusion 2 is per failure kind: some check of the error's kind is not Impossible. The node-specific form is proved in M4 (`optI_eq`, below) | A4 (`InEnv`), DrawOK, literals fit | Proof (Lean) |
| S2 refinement | `assumeSound` | A4, DrawOK, literals fit | Proof (Lean) |
| Features read are present | `depsI_ok`, `depsQ_ok`, `inEnv_present` | — | Proof (Lean) |
| S3 policies | `s3` (M4, below) | | Proof (Lean) |
| V1 proven safe, under contracts | `v1_safe`, `v1_safeB`, `v1_safeQ` | A4 (`Admissible contracts ρ`), DrawOK, literals fit | Proof (Lean), for expressions |
| V2 proven unsafe | `v2`, `v2B`, `v2Q` (M4, below) | | Proof (Lean), for a witness that passes re-evaluation |
| W1 widths | `widthI`, `widthB`, `widthQ`, over the trace `traceI/B/Q` of every computed value, including exact intermediates before their overflow check | A4, DrawOK, literals fit | Proof (Lean), for expressions |
| L2 (limitation) `a − a` is flagged but never fails | `Examples.l2_flagged`, `l2_never_fails` | — | Counterexample (Lean) |
| A possibly missing feature is flagged, and fails when missing | `Examples.missing_flagged`, `missing_fails` | — | Proof (Lean) |
| L1, L3–L5 | — | — | Test as in the source |
| M1 memory invariants (`Analysis.transition`) | preservation: `runEpochs_holds` (M4, below); the per-write check: `write_in_range` | | Proof (Lean) for the conditions; the OCaml transition walk's threading of facts is Test AN18, AN19 |
| Implementation agrees with the model (eval, checks, result interval, width) | — | — | CT only |

## M4: policies, policy analysis, stateful laws, invariants

### Pure policies ([algebra-laws.md](../algebra-laws.md), [multi-resource.md](../multi-resource.md), [feasibility.md](../feasibility.md))

The model is `Policy.lean` (`Pol`, `run`); the laws are in `PolicyLaws.lean`. `≡` is equality of `run` results, errors included.

| Law | Lean | Hypotheses | Status |
|---|---|---|---|
| A1 `id >>> P ≡ P ≡ P >>> id` | `a1_left`, `a1_right` | — | Proof (Lean) |
| A2 `>>>` associative | `a2` | — | Proof (Lean) |
| F1 `filter true_ ≡ id` | `f1` | — | Proof (Lean) |
| F2 `filter false_` gives the empty set (a success) | `f2` | — | Proof (Lean) |
| Filters keep exactly the candidates that satisfy the predicate, in order | `filterC_ok`, `filterC_sublist` | — | Proof (Lean) |
| R1 `rank ks >>> take 1 ≡ best ks` | `r1` | distinct ids | Proof (Lean) |
| R2 `rank` invariant under permutation | `r2` (on successes); the order is total and antisymmetric on distinct ids: `rkLe_total`, `rkLe_trans`, `rk_antisymm` | distinct ids | Proof (Lean) |
| IF1, IF2 literal conditions | `if1`, `if2` | — | Proof (Lean) |
| IF3 `if_ c P P ≡ P` | `if3` | `c` evaluates | Proof (Lean) |
| PR1 `both P Q >>> fst_ ≡ P` | `pr1` | `Q` succeeds on the input | Proof (Lean) |
| PR2 `both P Q >>> snd_ ≡ Q` | `pr2` | `P` succeeds on the input | Proof (Lean) |
| G1 guard: unchanged selection, accepted iff all satisfy, otherwise exactly the violators | `g1` | — | Proof (Lean) |
| Greedy feasibility: `0 ≤ used ≤ budget`, `used + remaining = budget`, `used` is the sum of selected costs, selection is a subsequence, one decision per candidate | `greedy_feasible` | — | Proof (Lean) |
| MR1 per-resource feasibility | `mr1` | — | Proof (Lean) |
| MR2 `pack [r]` is `greedy_pack` | `mr2` (equality of results, decisions translated) | — | Proof (Lean) |
| Failure, rejection, empty selection and success are distinct | `reject_succeeds` (a rejection is a success), `guard_empty`, `best_empty`, `take_empty` (empty selections are successes), `cands_rejected` (a rejection holds no candidates), `run_error_isEval` (a well-formed policy fails only with an evaluation error, never an invalid parameter) | `Pol.WF` for the last | Proof (Lean) |
| Implementation agrees with the model | — | — | CT `policy` cases |

### Policy-level analysis ([analysis.md](../analysis.md) §5, §6)

| Law | Lean | Hypotheses | Status |
|---|---|---|---|
| S3 soundness of the policy walk | `s3`: a success's candidates lie in the output candidate environment and the snapshot in the output context environment; a failure's kind is flagged among the walk's checks | `Pol.WF`; snapshot in the context environment; every candidate reached in the candidate environment with `DrawOK`; A7 (each `if_` condition has the same value under a candidate as under the snapshot); `max_candidates` bound for sums | Proof (Lean) |
| V1 for policies | `v1_policy`: no flagged check means the policy succeeds | as S3, with `Admissible contracts σ` | Proof (Lean) |
| C18 the single-environment walk is unsound | `c18_old_safe` (old walk flags nothing), `c18_fails` (both policies fail with overflow), `c18_flagged` (the corrected walk flags them) | — | Counterexample (Lean); fixed in OCaml (ADR 0025), Test AN20 |
| S1, node-specific: each check marked Impossible can be removed on its own | `optI_eq`, `optB_eq`, `optQ_eq`: evaluation with every check that is Impossible *at its own node* removed (`optI/B/Q`) equals checked evaluation, value or error | A4 (`InEnv`), DrawOK, literals fit | Proof (Lean) |
| Environments only refine | `assume_le`, `walk_le`, `walk_top`, `assume_top` | — | Proof (Lean) |
| V2 witness correctness | `v2`, `v2B`, `v2Q`, via `ov_admissible`: a witness with values in the site environment's facts, completed by any admissible valuation, is admissible, and re-evaluation shows the path conditions and the failure | environment below `top_env` (by `walk_le`); some admissible valuation exists | Proof (Lean). That the features a witness omits are never read by the site is a Sketch (`search` lists every dependency); Test AN-W |

### Stateful laws ([stateful-semantics.md](../stateful-semantics.md) §5)

The model is `Stateful.lean`: composition trees `Comp` (`atom`, `par`, `seq`) of atoms with a decision transition and an event transition, `stepC`, `reactC`, `readsC`, `writesC`, `seqToPar`. `≈s` is `SimS`: the same successes; where both succeed, related decisions and `Equiv` deltas.

| Law | Lean | Hypotheses | Status |
|---|---|---|---|
| P1 `par A B ≈s swap ∘ par B A` | `p1` | — | Proof (Lean) |
| P2 `seq` associative up to re-pairing | `p2_seq` (≡, errors included) | A1 | Proof (Lean) |
| P2 `par` associative up to re-pairing | `p2_par` (≈s; the same delta; which conflict is reported can differ) | — | Proof (Lean) |
| P4 `of_pure p`: `R = W = ∅`; in `par` with `B`, output `⟦p⟧`, memory `B`'s | `p4_footprint`, `p4` | — | Proof (Lean) |
| P5 a rejection under `when accepted T'` proposes no change | `p5` (the step succeeds with the empty delta) | — | Proof (Lean) |
| P6 `step` then `react` ≈s `react` then `step` | `p6`: same successes, equal decisions, memories equal on every cell | A1, A2, EntryLoc, `disjoint(W(E), R(D) ∪ R(T) ∪ W(T))`, `disjoint(W(T), R(E))` | Proof (Lean) |
| P7 `seq_to_par c ≡ c` | `p7`, with `seqToPar_foot` (the rewrite keeps footprints and soundness) | A1, A2 for every atom, EntryLoc | Proof (Lean) |
| Implementation agrees with the model (step, react, tables, conflicts) | — | — | CT `stateful` cases |

### Memory invariants ([stateful-semantics.md](../stateful-semantics.md) §5, [analysis.md](../analysis.md) §8)

| Law | Lean | Hypotheses | Status |
|---|---|---|---|
| Committing a good delta preserves a per-cell invariant | `apply_holds` | A1 | Proof (Lean) |
| A transition from an invariant memory proposes a good delta | `delta_good` (mutual with `deltas_good`) | A1; `TrInv`: each write site writes a good value whenever the memory it reads satisfies the invariant | Proof (Lean) |
| Steps, compositions and events | `step_good`, `stepC_good`, `reactC_good` | A1; `TrInvC` for every decision and event transition | Proof (Lean) |
| Preservation across epochs | `runEpochs_holds`: every committed memory satisfies the invariant; `runEpochs_error`: a failed epoch commits nothing | A1; `TrInvC`; the initial memory satisfies the invariant | Proof (Lean) |
| The analysis's per-write check implies `TrInv` for that write | `write_in_range` (S1 conclusion 1) | A4 for the valuation (memory included), DrawOK, literals fit | Proof (Lean) |
| Relational invariants are not preserved compositionally | `rel_counterexample`: `x := y` and `y := x` each keep `x ≤ y`; `all [x := y, y := x]` breaks it | — | Counterexample (Lean) |

### Randomness ([randomness.md](../randomness.md))

| Law | Lean | Hypotheses | Status |
|---|---|---|---|
| `Value.uniform`, `fnv1a`, `splitmix64` bit for bit | `uniform`, `fnv1a`, `splitmix64` (`Random.lean`) | 128 tries of the rejection loop (see the module) | Definition; CT `uniform` cases (replay) |
| The draw meets its contract (`DrawOK`) | `uniform_range` | 64-bit bound | Proof (Lean) |
| The draw is uniform (no modulo bias) | — | SplitMix64 output assumed uniform | Sketch; statistical, not replay. Tests in `test/random_tests.ml` |
