# ADR 0013 — Feature contracts, registry and audit

Status: accepted (2026-12-30)

## Context
Features are the only boundary between the algebra and the world. Their type and unit were checked. Purity, missingness, provenance, freshness and range were assumptions in comments, and the external review asked for "stronger feature contracts and registry semantics" (review-notes). The laws, replay and any future compilation all rest on these assumptions.

## Decisions
1. **A contract is data, separate from the feature** (`Contract.t`, keyed by name). Getters stay closures supplied by adapters; contracts can be listed, printed and later serialized without them.
2. **A registry is optional.** `Registry.check_policy` is a separate check from `Check.policy`, so the pure algebra needs no registry. A registry validates itself: dependencies are known and acyclic, and volatility and missingness propagate along `derived_from`.
3. **Nondeterminism enters through the snapshot.** A `Volatile` feature cannot be used by a policy; the adapter captures its value in the snapshot.
4. **The conservative default is "may be missing".** Partiality analysis (`Registry.partial`) is sound under the contracts: `Missing_feature` arises only for listed features.
5. **Run-time checks are explicit:**
   - freshness before evaluation (`check_freshness`; an unreported age fails);
   - a debug audit that evaluates getters twice and checks ranges and missingness, and tests memory lens laws.
   - The audit detects violations and cannot prove their absence; this is stated wherever it is documented.
6. **Features carry their value-type witness** (`Feature.ty`), so range checks can inspect integer values. `Feature.instrument` re-wraps a getter under the same identity, for audit.

## Consequences
- New modules `Contract`, `Registry` and `Audit`; errors `Unregistered_feature`, `Volatile_feature`, `Invalid_contract`, `Dependency_cycle`, `Stale_feature` and `Contract_violation`.
- The inference example declares contracts for all its features; all 13 acceptance policies check against them and are total (no missing-value failures).
- Not done: static use of ranges (interval analysis for overflow freedom), per-candidate missingness, versioned contracts.
