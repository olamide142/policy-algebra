# ADR 0014 — Multi-resource packing

Status: accepted (2026-12-30)

## Context
Every allocation so far had one budget. Runtime admission (CPU, memory, GPU) and financial allocation (capital, risk limits, venue quotas) need several constraints at once, `A·x ≤ b`. This was the third item on the owner's priority list and a gap in three benchmark rows.

## Decisions
1. **A new constructor `Pack`, not a generalized `Greedy_pack`.**
   - `Pack : ('s, 'c) resource list -> ('s, 'c Ranked.t, 'c Packing.t) t`, with resources built by `Policy.resource name ~cost ~budget`.
   - `Greedy_pack` and `Allocation` are unchanged, so their laws, examples and scalar accessors (`used`, `remaining`) keep their meaning.
   - Law MR2 ties the two together: a one-resource `pack` selects exactly what `greedy_pack` selects.
2. **A new collection, `Packing`,** with per-resource reports (`resources`), per-candidate decisions that name the blocking resources, and `verify`. It is abstract and injective, like the other collections.
3. **The semantics is vector greedy first-fit in ranking order:**
   - a candidate is accepted iff it fits every remaining budget;
   - every cost is evaluated;
   - errors follow the order budgets, then candidates, then resources.
4. **Resources are named, and per-resource units are checked statically.** Names must be distinct and nonempty, so reports and blocking sets are unambiguous.
5. **Aggregates range over packings** (`Of_packing`); outcomes summarize them (`Outcome.of_packing`).
6. **Explicitly out of scope:** fair share (DRF), optimization, multi-bin placement and divisible resources. Their requirements are recorded in [multi-resource.md](../multi-resource.md).

## Consequences
- An 18th policy constructor. The record fields are named `resource`, `demand` and `limit`, so that opening `Policy` does not shadow user record fields called `cost` or `budget`.
- No benchmark row moves to "E":
  - fair share needs fairness across users;
  - replica placement needs assignment and topology.
  - Both now have their feasibility step.
