# Feature contracts

A feature's type and unit are checked statically ([semantics.md](semantics.md), ADR 0007). Everything else an adapter promises about a feature used to be an unchecked comment: that the getter is pure, when it can be missing, where the data comes from, how recent it is, its range. This document makes those promises explicit data, says what the library does with them, and says what it cannot do.

Implementation: `lib/contract.ml`, `lib/registry.ml`, `lib/audit.ml`. Tests: `test/contract_tests.ml` (CT1–CT7). Decision record: [ADR 0013](adr/0013-feature-contracts.md). Example: `Inference_requests.contracts`.

## 1. Identity

A feature's identity is `namespace.name`, with declared scope (candidate or snapshot), value type and unit. Two uses of one name with different metadata are a `Feature_conflict`. This was already checked within one policy, and the registry now also checks each use against the registered declaration. The getter is never part of the identity.

Library-internal features live in reserved namespaces: `memory`, declared by `Memory`, and `outcome`, declared by `Outcome` and `Env`. They are never registered; registry checks skip them.

## 2. A contract

| Field | Meaning | Default | Used by |
|---|---|---|---|
| `missing` | `Never_missing` or `May_be_missing` | `May_be_missing` (conservative) | `Registry.partial`; audit |
| `determinism` | `Deterministic` (a function of the snapshot and candidate) or `Volatile reason` | `Deterministic` | `Registry.check_*` rejects volatile features; audit tests the claim |
| `source` | where the data comes from (a name) | none | `Registry.sources` |
| `derived_from` | features this one is computed from | none | `Registry.dependencies`, `validate` |
| `max_age` | the oldest a value may be, in the adapter's clock units | none | `Registry.check_freshness` |
| `range` | inclusive bounds on an integer value | none | audit |
| `description` | prose | none | printing |

**Contract determinism and feature purity.** A contract's `determinism` is checked by the registry, which is optional. A feature's own classification (`~purity:Pure`, ADR 0017) travels with the feature value and is what rewrites consult. A feature declared `Pure` whose contract says `Volatile` is a contradiction in the adapter. Neither check proves the getter's behaviour; `Audit` can detect violations.

Volatile features may not be used by a policy. The rule is that **nondeterminism enters through the snapshot**. A clock read, a live counter, or a remote call is captured once into the snapshot. The policy then reads the captured value, which is a deterministic feature. This keeps the semantics of every policy a function of its inputs, and that is what the laws ([algebra-laws.md](algebra-laws.md), [stateful-semantics.md](stateful-semantics.md)) and replay (ST1) need. Randomness is the same: it comes from an explicit seed in the snapshot (ADR 0011).

## 3. Static checks

`Registry.validate` checks the registry itself:
- **Dependencies:** every dependency is registered, and dependencies are acyclic (`Dependency_cycle`, reported once per cycle).
- **Volatility propagates:** a feature derived from a volatile feature must be volatile.
- **Missingness propagates:** a feature derived from one that may be missing may itself be missing. If the derivation handles absence, the dependency should say so by declaring that the derived feature is total.
- **Ranges:** a range must be non-empty, on an integer feature.

`Registry.check_policy` and `Registry.check_stateful` check uses: every used feature must be registered (`Unregistered_feature`), must agree with its contract (`Feature_conflict`), and must not be volatile (`Volatile_feature`).

These checks are separate from `Check.policy`. A policy is well formed without a registry, so the pure algebra stays usable with no registry at all; a deployment that has one adds this check.

## 4. Analyses

**Partiality.** `Registry.partial reg uses` lists the used features that may be missing. Unregistered features are included, because unknown counts as "may be missing".

*Claim (CT6).* If every contract holds, evaluation fails with `Missing_feature f` only for `f ∈ partial`. In particular, an empty `partial` means the policy never fails for a missing value.

*Proof.* `Missing_feature f` is raised only when `f`'s getter returns `None`. A `Never_missing` contract says it never does.

**Lineage.** `dependencies` is the transitive closure of `derived_from` over the used features. `sources` is the set of data sources at the leaves (and wherever declared). Together they answer "what data does this policy depend on?", which is what invalidation, access review and replay need.

**Freshness.** `check_freshness reg ~age uses` is a run-time check before an evaluation: each used feature with a `max_age` must have a reported age within it (`Stale_feature`). An unreported age is an error, not a pass. This complements `Proposal.validate`, which checks the whole snapshot's version *after* the decision. Freshness checks each input's age *before* it.

## 5. Audit (debug mode)

`Audit.candidate log reg k` and `Audit.snapshot log reg k` return the same feature, with its getter wrapped. Each read calls the getter twice on the same input and records a `Contract_violation` in `log` if:
- the two answers differ;
- the value is missing but the contract says `Never_missing`; or
- an integer value is outside its range.

The first answer is returned, so results do not change (CT4).

`Audit.lenses` tests the memory lens laws at a given memory for listed cells: read after write, independence of cells, and last write wins (CT5).

**Detection, not proof.** An audit observes one execution. A getter that reads a clock or a counter shows up when two consecutive calls differ. A getter that depends on hidden state that did not change between the two calls does not show up. Neither does one that is only wrong on inputs the run did not reach. A clean audit is evidence of purity, never a proof. The same holds for the lens audit, which checks the listed cells at one memory. Auditing doubles getter calls and uses a mutable log, so it is for tests and debugging, never production.

## 6. What contracts do not cover yet
- **No proof of range-based facts.** Ranges are checked by audit but not used statically. An interval analysis over expressions could use them to prove that arithmetic cannot overflow (relevant to fixed-point work and compilation).
- **Missingness by candidate:** for example, "missing only for batch jobs".
- **Freshness of memory:** policy-local memory is current by construction, but authoritative state is not.
- **Versioned contracts and migration.**
- **Who may read a feature:** access control.
