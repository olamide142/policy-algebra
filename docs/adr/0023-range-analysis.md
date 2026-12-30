# ADR 0023 — Static range and arithmetic-safety analysis

Status: accepted (2026-12-30)

## Context
Every arithmetic operation is checked at run time (ADRs 0007, 0022). A compiler or hardware backend needs to know which checks can never fire, and how many bits each value needs. Contracts declare ranges (ADR 0013), but nothing used them statically. The owner asked for this to begin a general analysis framework, and for the portable IR to wait until the semantics and analyses it depends on are established.

## Decision
1. **An interval abstract domain** (`Interval`):
   - endpoints are exact integers (`Wide`), so the domain never overflows;
   - `bot` means unreachable;
   - "unknown" is the full 64-bit range.
2. **An abstract interpretation** (`Analysis`):
   - It covers every expression constructor, integer, rational (value hull, numerator, denominator) and fixed-point (`mul_div` with its exact product), and every policy constructor, including the implicit checks of packing and aggregates.
   - Each node that can fail gets one check per failure kind: *impossible*, *possible* or *certain*.
3. **Contracts are the assumptions:** range and missingness, with unknown as the default. Assumptions can also be added by feature or by name, for memory invariants.
4. **Branch-sensitive refinement:** `and_` / `or_` / `not_`, comparisons against intervals, Boolean features, filters and `if_` branches refine the environment. A value that a predicate has read is known to be present afterwards.
5. **Three verdicts, each with its own evidence:**
   - *proven safe* requires every reachable check to be impossible, a proof;
   - *proven unsafe* requires a witness valuation that the library's evaluator confirms;
   - everything else is *inconclusive*.

   A search that finds nothing never yields *safe*.
6. **One evaluator.** `Expr.eval` is now `Expr.eval_with` over getters. Witnesses run through `eval_with` over a valuation, so there is no second model of the semantics to drift.
7. **Runtime checks are kept.** The evaluator is unchanged and checks everything. `required_checks` lists what a backend must keep.
8. **Bit widths.** Each node reports the bits its results and exact intermediates need, including rational cross-products and rank-key comparisons. The report gives the widest.
9. **Memory invariants.** `Analysis.transition` checks that a transition preserves assumed cell ranges (the inductive step). Stateful decisions are then analysed under those ranges.
10. **Explanations:** `explain` prints the verdict, the witness, the width, and every node with its value, its origin (contract, refinement) and its checks.

## Consequences
- **Specification:** [analysis.md](../analysis.md). The soundness theorems S1–S3, V1, V2, W1 and M1 carry proof sketches. §10 is laid out for mechanization.
- **Measured:** PID is proven safe in a 27-bit datapath with inductive invariants. DRF's share ranking is safe in 41 bits; its usage invariant is relational and so not shown (L6).
- **Limitations,** each with a test: non-relational intervals, independent contracts, a sufficient condition for rational representability, no refinement through rational comparisons, and no multi-candidate witnesses.
- The analysis is optional: nothing in evaluation depends on it.

## Not decided
- Relational domains (octagons) and exact rational intervals.
- Using the analysis in `Check` or in a registry-level gate.
- Exploiting the analysis in a backend: that waits for the IR, which waits for the formal-verification work proposed in [proposals/formal-verification.md](../proposals/formal-verification.md).
