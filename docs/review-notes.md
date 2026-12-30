# External review notes (2026-12-30)

An external review of the repository (documentation and code; the reviewer did not run the tests) made the findings below. Each is recorded with its status. A "Done" entry names the change; a "Planned" entry names where it is tracked.

## Findings

| Finding | Recommendation | Status |
|---|---|---|
| Untraced evaluation still builds trace data; the filter trace uses repeated list membership (quadratic) | Avoid unnecessary tracing work | **Done.** Trace steps are thunks, built only when tracing. The filter trace is a linear merge. Measured at n = 100 000: untraced filter 55 s → 5 ms; traced 57 s → 17 ms (`bench/bench.ml`). Property `T1` pins the trace content. |
| The decision-only relation `≈d` is not transitive when failures are allowed | Tighten the mathematical definitions | **Done.** [algebra-laws.md](algebra-laws.md) now states that `≡` and `≈s` are equivalences and congruences, and that `≈d` is only a compatibility relation. Every rewrite preserves at least `≈s`. |
| Filter fusion can change which error is reported | Make the required equivalence strength configurable during optimization | **Done.** `Rewrite.simplify ~preserve:(Exact \| Decision_and_success)` is required; `Exact` omits fusion. Law `S4`. |
| Only integer and Boolean values | Investigate fixed-point arithmetic, units and richer value types | **Partly done.** Seeded explicit randomness (ADR 0011) also added. Multiplication, explicit-rounding division and a unit algebra (ADR 0007). Fixed-point and rationals are deferred there, with the reason. |
| State is the next major research challenge: `P : S × X × M → Y × M'`, with policy-local memory distinct from authoritative state | Implement a formal stateful algebra, keeping the pure algebra as an independently analyzable subset | **First slice done** (ADR 0006). The pure algebra is unchanged, and stateful decisions are ordinary policies. Round robin, GCRA and token-bucket limiting, and retry with backoff are expressed and tested. Event-driven transitions followed (ADR 0008: LRU and LFU). **Formal treatment done** (ADR 0012, [stateful-semantics.md](stateful-semantics.md)): delta semantics, sequential and simultaneous composition of transitions and of whole policies, read/write conditions, failure and rejection, event/decision interaction, per-seed and distributional equivalence. It includes laws with proofs, counterexamples and property tests, and the pure algebra embeds unchanged (`Stateful.of_pure`). |
| Feature getters are assumed pure | Stronger feature contracts and registry semantics | **Done** (ADR 0013, [feature-contracts.md](feature-contracts.md)). Contracts declare missingness, determinism, source, derivation, maximum age and range. An optional registry checks its own consistency and each use. Partiality, lineage and freshness analyses are provided. A debug audit evaluates getters twice and tests memory lens laws. It detects impurity and cannot prove purity. |
| Single-resource allocation | Multidimensional feasibility | **Planned** (README R-track for resources). Not started. |
| Snapshot validation compares versions only | Authoritative resource revalidation at commit | **Planned.** `Proposal.validate` checks only the version. The intended extension is a commit-time check of the proposal's read set and resource claims against authoritative state. |
| No portable serialization | A language-neutral policy IR | **Planned.** Not started. |

## Direction
The reviewer advises against starting the processor or Rust backend until the mathematics and semantics settle, because those will determine what a backend must support. This project follows that advice: hardware and alternative backends stay out of scope for now.
