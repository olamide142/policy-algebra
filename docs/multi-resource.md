# Multi-resource allocation

`Policy.pack` generalizes `greedy_pack` from one budget to a vector of budgets: `k` named resources (CPU, memory, GPU; or capital, risk limit, venue quota), each with a nonnegative budget, and a nonnegative cost per candidate in each. The result is a feasible 0/1 selection: `A·x ≤ b`.

Implementation: `lib/packing.ml` (the algorithm and `verify`), `Policy.pack` / `Policy.resource`, `Eval` (trace step `Packed_vector`), `Check`. Tests: `test/packing_tests.ml` (MR1–MR7, C12–C14). Example: `examples/node_admission.ml` (CPU, memory and GPU on one node, with contracts). Decision record: [ADR 0014](adr/0014-multi-resource-packing.md).

## 1. Semantics

```text
⟦pack [(r₁, c₁, B₁); …; (r_k, c_k, B_k)]⟧(s, x₁ … x_n)
  b   := (B₁(s), …, B_k(s))                  budgets, in resource order; each ≥ 0
  ρ₀  := b
  for i = 1 … n:                              ranking order
    cᵢ := (c₁(s, xᵢ), …, c_k(s, xᵢ))          resource order; each ≥ 0
    if cᵢ ≤ ρᵢ₋₁ componentwise:  select xᵢ;  ρᵢ := ρᵢ₋₁ − cᵢ
    else:                        skip xᵢ, blocked by {r_j | c_{ij} > ρ_{i−1,j}};  ρᵢ := ρᵢ₋₁
```

- **Errors.**
  - Budgets are evaluated first and costs second, and the first error is the result.
  - A negative budget is `Negative_budget`; a negative cost is `Negative_cost`.
  - Every candidate's costs are evaluated, including candidates that cannot fit, so a missing cost is never hidden by a full budget. This is the same rule as `greedy_pack`.
- **Static checks.** At least one resource; distinct resource names; each cost's unit equals its budget's unit; no negative literal budget.

## 2. Invariant

By induction on `i`, every component of `ρᵢ` satisfies `0 ≤ ρᵢ ≤ ρᵢ₋₁ ≤ b`: a candidate is accepted only when `0 ≤ c_{ij} ≤ ρ_{i−1,j}` for every `j`. Hence, per resource:
- `used_j = b_j − ρ_{n,j} = Σ_{selected} c_{ij}`;
- `0 ≤ used_j ≤ b_j`.

No subtraction can overflow. `Packing.verify` replays the stored decisions to recheck this, including that each skip names exactly its blocking resources.

## 3. Laws

| # | Law | Evidence (ADR 0020) |
|---|---|---|
| MR1 | Feasibility: per resource, the selected costs sum to `used ≤ budget`, and `used + remaining = budget` | Proof (§2 invariant); Proof (Lean) `mr1`; Test |
| MR2 | `pack [r]` selects exactly what `greedy_pack ~cost ~budget` selects, with equal `used` and `remaining` | Proof; Proof (Lean) `mr2` (equal results, errors included, with decisions translated); Test |
| MR3 | Permuting the resources does not change the selection | Proof; Test |
| MR4 | Agrees with an independent reference implementation, including blocking resources | Test (reference implementation) |
| MR5 | **Online.** For a ranking `x₁ … x_n` and any prefix `x₁ … x_m`, `pack` on the prefix selects `selected ∩ {x₁ … x_m}` | Proof; Test |
| MR6 | A slack resource, with budget at least the total cost of all candidates, changes nothing | Proof; Test |
| MR7 | Aggregates over a packing (`Of_packing`): `count` is the number selected; `sum` of a resource's cost is its `used`. Members are visited in ranking order | Sketch; Test |

**Proofs** (hand-written; MR1 and MR2 are also machine-checked about the Lean model, `formal/PolicyAlgebra/PolicyLaws.lean`).
- **MR2.** With `k = 1`, the acceptance test `c ≤ ρ` and the update `ρ − c` are those of `greedy_pack`.
- **MR3.** The test "`c_j ≤ ρ_j` for every `j`" and the componentwise update do not depend on the order of `j`.
- **MR5.** Whether `x_i` is selected depends only on `x₁ … x_i`.
- **MR6.** The slack component never falls below the remaining total cost, so it never blocks.

**Feasibility under composition.** The disjoint-shares theorem of [feasibility.md](feasibility.md) holds per resource. If `k` packers use budget vectors `b⁽ⁱ⁾` with `Σᵢ b⁽ⁱ⁾ ≤ B` componentwise, their total use is at most `B` componentwise. The proof is the scalar one, applied to each component.

## 4. Counterexamples

- **C12: not monotone in the constraints.** With items `a = (cpu 2, mem 1)` and `b = (cpu 2, mem 0)` and budgets `cpu 2, mem 0`:
  - packing on CPU alone selects `a`;
  - adding the memory constraint skips `a`, which leaves room for `b`, so `b` is selected.
  - Adding a constraint does not shrink the selection to a subset of the old one. Selection sets are therefore not refinable by adding resources, and a cheaper pre-check on a subset of resources is not a sound filter for which candidates *will* be selected. It is sound only for which candidates *cannot* be selected (a candidate that exceeds a budget alone).
- **C13: not optimal.** With budget 4 and costs `3, 2, 2` in rank order, greedy selects `{a}`, but `{b, c}` is feasible and larger. `pack` is a heuristic with a precise specification (priority order first), not a solver.
- **C14: scalarizing is not vector packing.** Summing resources into one budget (`cpu + mem ≤ 4`) admits `a = (cpu 3, mem 0)` under budgets `(2, 2)`, which vector packing correctly rejects. Resources with different units cannot be summed at all: `Check` rejects the sum.

## 5. What this does not solve

- **Fair share.** Max-min fairness and Dominant Resource Fairness allocate across *users* by progressive filling over the users' dominant shares. They need iteration over allocation rounds, per-user accumulated state, and comparison of ratios (`used_r / capacity_r`) without loss of precision. The ratio comparison is exact by cross-multiplication (`a·d < c·b`) within checked 64-bit arithmetic, but there is no ratio type (README priority 4). `pack` provides the feasibility step of such a policy, not the fairness.
- **Optimization.** Maximizing utility subject to `A·x ≤ b` is multi-dimensional knapsack, NP-hard. Exact or LP-based solvers are mechanisms outside the algebra. A policy could *propose* with `pack` and an external solver could *improve* the result, with both checked by the same feasibility contract.
- **Placement across many nodes.** Assigning candidates to bins (nodes, accounts) is an assignment, not a selection. It needs an output type mapping candidates to bins, plus topology constraints such as anti-affinity and spreading.
- **Divisible resources and partial allocation:** fractional fills, as in finance position sizing.
