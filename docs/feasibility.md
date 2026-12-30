# Feasibility (v0.1)

## Contracts
For input candidates `C`, selected `A`, a mandatory per-candidate predicate `f`, nonnegative costs `c` and budget `B`:

- **Subset**: `A ⊆ C`, with distinct identities. This holds for every `Selection` and `Allocation`, by construction: they are subsequences of their input (properties 1–2, 13).
- **Candidate feasibility**: `∀ a ∈ A. f(s, a) = true`. Guaranteed when `f` is applied with `filter` **before** selection. Applying it after selection is a different policy (counterexample C1).
- **Joint feasibility (one resource)**: `Σ_{a∈A} c(s, a) ≤ B(s)`. Guaranteed by `greedy_pack` and checked by `Allocation.verify`.
- **Joint feasibility (several resources)**: `Σ_{a∈A} c_r(s, a) ≤ B_r(s)` for every resource `r`. Guaranteed by `pack` and checked by `Packing.verify` ([multi-resource.md](multi-resource.md)).
- **Not guaranteed**: temporal feasibility (whether a proposal is still valid when committed; that needs runtime revalidation against authoritative state, README §7.6), and optimality (greedy packing is a heuristic).

## Greedy packing invariant
Let `r₀ = B ≥ 0`. At step `i` the scan accepts candidate `xᵢ` only if `0 ≤ c(xᵢ) ≤ rᵢ`, setting `rᵢ₊₁ = rᵢ − c(xᵢ)`; otherwise `rᵢ₊₁ = rᵢ`.

By induction, `0 ≤ rᵢ₊₁ ≤ rᵢ ≤ B`. With `remaining = rₙ` and `used = B − rₙ`, this gives `0 ≤ used ≤ B`, `used + remaining = B`, and `used = Σ` of accepted costs. Every subtraction has `0 ≤ c ≤ r`, so none can overflow. (Tests: property 12; feasibility unit tests. **Proof (Lean)** `greedy_feasible`, about the Lean model: the four facts above, the selection is a subsequence of the input, and there is one decision per candidate, in order; see [formal/ledger.md](formal/ledger.md).)

## Composition theorem (disjoint shares)
**Claim.** Suppose policies `P₁ … Pₖ` each satisfy `0 ≤ usedᵢ ≤ bᵢ`, with shares `bᵢ ≥ 0` and `Σ bᵢ ≤ B`. Then `Σ usedᵢ ≤ B`.

**Proof.** `Σ usedᵢ ≤ Σ bᵢ ≤ B`, term by term. ∎

**Conditions.** The claim is about accounting only. It is stated for one resource; it holds per resource for vector budgets ([multi-resource.md](multi-resource.md) §3). It needs shares that are fixed before evaluation, and sums computed with checked arithmetic: `Value.checked_add` treats overflow as a failure, not wraparound. It says nothing about overlapping resources, shares that change between evaluations, or two policies selecting the same candidate. Those are later research (README §8.4).

**Expressing shares in the algebra.** Since Phase 5a a share can be a context expression, such as `Expr.(sub capacity reserve)` or `Expr.(min_ capacity limit)`, evaluated once from the snapshot. Subtraction is checked, so a share computation that overflows is an error rather than a wrapped budget.

**Tested** by law `B1`, which splits a random budget into two shares, packs disjoint halves of a random set, and checks the total. Counterexample `C2` shows why the shares are needed: two packers given the full budget `5` each use `4`.
