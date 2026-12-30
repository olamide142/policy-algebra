# External review notes (2026-12-30)

An external review of the repository (documentation and code; the reviewer did not run the tests) made the findings below. Each is recorded with its status. A "Done" entry names the change; a "Planned" entry names where it is tracked.

## Findings

| Finding | Recommendation | Status |
|---|---|---|
| Untraced evaluation still builds trace data; the filter trace uses repeated list membership (quadratic) | Avoid unnecessary tracing work | **Done.** Trace steps are thunks, built only when tracing. The filter trace is a linear merge. Measured at n = 100 000: untraced filter 55 s → 5 ms; traced 57 s → 17 ms (`bench/bench.ml`). Property `T1` pins the trace content. |
| The decision-only relation `≈d` is not transitive when failures are allowed | Tighten the mathematical definitions | **Done.** [algebra-laws.md](algebra-laws.md) now states that `≡` and `≈s` are equivalences and congruences, and that `≈d` is only a compatibility relation. Every rewrite preserves at least `≈s`. |
| Filter fusion can change which error is reported | Make the required equivalence strength configurable during optimization | **Done.** `Rewrite.simplify ~preserve:(Exact \| Decision_and_success)` is required; `Exact` omits fusion. Law `S4`. |
| Only integer and Boolean values | Investigate fixed-point arithmetic, units and richer value types | **Done for arithmetic.** Seeded explicit randomness (ADR 0011). Multiplication, explicit-rounding division and a unit algebra (ADR 0007). Exact rationals and `mul_div` over a wide intermediate (ADR 0022). Rational features and memory remain open. |
| State is the next major research challenge: `P : S × X × M → Y × M'`, with policy-local memory distinct from authoritative state | Implement a formal stateful algebra, keeping the pure algebra as an independently analyzable subset | **First slice done** (ADR 0006). The pure algebra is unchanged, and stateful decisions are ordinary policies. Round robin, GCRA and token-bucket limiting, and retry with backoff are expressed and tested. Event-driven transitions followed (ADR 0008: LRU and LFU). **Formal treatment done** (ADR 0012, [stateful-semantics.md](stateful-semantics.md)): delta semantics, sequential and simultaneous composition of transitions and of whole policies, read/write conditions, failure and rejection, event/decision interaction, per-seed and distributional equivalence. It includes laws with proofs, counterexamples and property tests, and the pure algebra embeds unchanged (`Stateful.of_pure`). |
| Feature getters are assumed pure | Stronger feature contracts and registry semantics | **Done** (ADR 0013, [feature-contracts.md](feature-contracts.md)). Contracts declare missingness, determinism, source, derivation, maximum age and range. An optional registry checks its own consistency and each use. Partiality, lineage and freshness analyses are provided. A debug audit evaluates getters twice and tests memory lens laws. It detects impurity and cannot prove purity. |
| Single-resource allocation | Multidimensional feasibility | **Done** (ADR 0014, [multi-resource.md](multi-resource.md)). `Policy.pack` is vector greedy packing with `A·x ≤ b` guaranteed and verified, laws MR1–MR7 (it reduces to `greedy_pack` for one resource), and counterexamples showing it is not monotone in the constraints, not optimal and not scalarizable. Fair share, optimization and multi-bin placement remain open. |
| Snapshot validation compares versions only | Authoritative resource revalidation at commit | **Planned.** `Proposal.validate` checks only the version. The intended extension is a commit-time check of the proposal's read set and resource claims against authoritative state. |
| No portable serialization | A language-neutral policy IR | **Proposal only** ([proposals/portable-ir.md](proposals/portable-ir.md)); implementation held by the owner. |

## Direction
The reviewer advises against starting the processor or Rust backend until the mathematics and semantics settle, because those will determine what a backend must support. This project follows that advice: hardware and alternative backends stay out of scope for now.

## Semantic hardening review (2026-12-30)

| Finding | Recommendation | Status |
|---|---|---|
| Composition and transitions could run without validation | Abstract checked type at every execution entry point | **Done** (ADR 0015): `Transition.checked`, `Compose.checked`; compile-fail tests |
| Memory cells identified by strings (`t[x]` collides with entry `x` of `t`) | Structured, schema-owned identities and collision tests | **Done** (ADR 0016): `Cell`, `Memory.schema`, `Schema_conflict`; tests H1–H4 |
| Read sets inferred from namespaces; arbitrary getters can read memory or have effects | Sound dependency and effect analysis; unknown dependencies block unsafe rewrites | **Done** (ADR 0017): feature classifications with conservative defaults, footprints, `Reserved_namespace`, fusion gated on purity, `Compose.seq_to_par` gated on footprints; tests H5–H9, C15, P7 |
| Output units could be relabelled | Preserve units across decisions, outcomes and memory | **Done** (ADR 0018): `Check.output_measure`, `Output_unit_mismatch`, branch-unit check; test U2. `observe` rescaling remains an assumption (A5) |
| "Random", "independent", "uniform" and "reproducible" conflated | Separate the notions | **Done** (ADR 0019, [randomness.md](randomness.md)); adversarial aliasing R4 |
| Laws did not say what they rest on | Ledger of enforced vs external assumptions; evidence levels | **Done** (ADR 0020; [stateful-semantics.md](stateful-semantics.md) §0, §7) |
| Stateful input/output pipelines | Investigate without replacing composition | **Investigated** (ADR 0021, [pipelines.md](pipelines.md)); prototype with laws PL1–PL3 in tests only |
| Portable serialization, compiler optimization, hardware lowering | Not before the semantic guarantees | **Deferred**, by decision (ADR 0020) |

## Range analysis (Phase 7b, 2026-12-30)

| Request | Status |
|---|---|
| Abstract interval domain with known, unknown and unreachable ranges | **Done** (`Interval`; unknown = the 64-bit range, `bot` = unreachable) |
| Ranges through integer, rational and fixed-point expressions; contracts as assumptions | **Done** (`Analysis`, `of_registry`) |
| Rounding, division by zero, signed boundaries, rational representability, intermediate failures | **Done** (exact `Wide` endpoints; I5; Q♯2; `mul_div` products) |
| Branch-sensitive refinement | **Done** for filters, `if_`, `and_`/`or_`/`not_`, comparisons and Boolean features; not through rational comparisons (L5) |
| Safe / unsafe / inconclusive; never safe by search | **Done** (proof for safe, checked witness for unsafe) |
| Preserve runtime checks | **Done** (evaluator unchanged; `required_checks`) |
| Soundness conditions, counterexamples | **Done** ([analysis.md](analysis.md) §2, §9; L1–L6) |
| Tested against evaluation and an independent reference | **Done** (AN-S, AN-W, AN-P against `Expr.eval`/`Eval`; AN-B against the decimal oracle; 26 mutants caught) |
| Minimum bit widths | **Done** (W1; PID 27 bits, DRF 41 bits) |
| Inspectable, explainable | **Done** (`explain`, fact origins, `required_checks`) |
| Specification for machine-checked proofs | **Done** ([analysis.md](analysis.md) §10); proposal in [proposals/formal-verification.md](proposals/formal-verification.md) |
| No portable IR yet | **Held**, by decision |

## Formal verification, M1–M3 (2026-12-30)

| Request | Status |
|---|---|
| Lean 4, in `formal/`, Lean and Mathlib pinned | **Done** (Lean `v4.37.1`, Mathlib `v4.37.1` at `58f6e1ab…`; `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`) |
| Correspondence between documents, OCaml and Lean | **Done** ([formal/correspondence.md](formal/correspondence.md); every Lean module's header names its OCaml files) |
| Memory cells, deltas, transitions, sequential composition, non-interference | **Done** (M1: D1–D5, L1–L2, T1–T8, P3; C9–C11 as checked counterexamples) |
| Checked integer, rational, fixed-point arithmetic: representability, rounding, failure | **Done** (M2; law W **corrected**: the unconditioned form was false) |
| Interval analysis soundness relative to evaluation and contracts | **Done** (M3: I1–I7, Q♯1–Q♯5, S1, S2, V1 and W1 for expressions) |
| Cross-language conformance with reproducible seeds | **Done** (`test/conformance/gen.ml` + `formal/scripts/Conformance.lean`; seeds 1–5 × 15087 cases, 0 mismatches; byte-identical output per seed) |
| Boundary cases and counterexamples | **Done** (`Arith.lean`, `Rational.lean`, `Examples.lean`; boundary operands in every conformance run) |
| No `sorry`/`admit` | **Done** (axiom audit over all 1664 declarations, plus a textual scan; both run in CI) |
| Axioms, assumptions, trusted components | **Done** ([formal/README.md](formal/README.md) §4–§5) |
| Theorem ledger | **Done** ([formal/ledger.md](formal/ledger.md)) |
| Verified model versus tested implementation | **Done**: separated in every document; "Proof (Lean)" only for machine-checked theorems |
| Reproducible commands, separate CI target | **Done** (`make -C formal …`; `.github/workflows/formal.yml`) |
| JSON dependency only in the harness | **Done** (`yojson`, `:with-test`, linked only by `test/conformance/dune`) |
| OCaml semantics and demos preserved | **Done** (no change under `lib/` or `examples/`) |
| Portable IR | **Held** until M1–M3 are reviewed (M4 followed first) |
| Remaining | M4 (policies, P1, P2, P4–P7, S3, V2, memory invariants); S1's conclusion 2 is proved per failure kind, while its per-node form is tested |

## Formal verification, M4 (2026-12-31)

M1–M3 were accepted as completed formal-model milestones, subject to CI reproduction (the formal workflow passed on `99b061a`) and their documented assumptions. M4 was requested before the portable IR.

| Request | Status |
|---|---|
| Typed policy syntax and executable semantics in Lean | **Done** (`Policy.lean`: `Pol : Ty → Ty → Type`, `run`, in OCaml's evaluation order) |
| Filtering, ranking, deterministic tie-breaking, selection, greedy packing, multi-resource allocation, aggregation, verdicts, composition | **Done** (all modelled; R1, R2 on distinct ids, G1, greedy feasibility, MR1, MR2, A1, A2, F1, F2, IF1–IF3, PR1, PR2 proved) |
| Laws P1, P2, P4–P7 | **Done** (`Stateful.lean`; also P3 for composition trees) |
| S3 and V2 | **Done** (`s3`, `v1_policy`; `v2`, `v2B`, `v2Q` for witnesses that pass re-evaluation). **Finding C18:** the OCaml policy walk was unsound; fixed with two environments (ADR 0025), test AN20 |
| Memory invariants across epochs | **Done** for per-cell invariants (`runEpochs_holds`; failed epochs commit nothing). Relational invariants: checked counterexample |
| Node-specific S1, for eliminating individual checks | **Done** (`optI_eq`, `optB_eq`, `optQ_eq`) |
| Strengthen `Analysis.update` | **Done**: unreachable only if the range is empty and the value cannot be missing, in OCaml and Lean; `inEnv_update` lost its side condition |
| Distinguish failure, rejection, empty selection, success | **Done** (separate in the model; `reject_succeeds`, `guard_empty`, `best_empty`, `take_empty`, `cands_rejected`, `run_error_isEval`) |
| Conformance for policies, Boolean features, ranking, packing, aggregates, tables, stateful composition, events | **Done** (`policy` and `stateful` cases; seeds 1–5 × 21087 cases, 0 mismatches) |
| Bit-exact draw conformance, separate from statistics | **Done** (`Random.lean`, `uniform` cases; the range contract is proved; uniformity is not claimed by the tests) |
| Assumptions, boundaries, counterexamples, unsupported capabilities documented | **Done** (ledger, correspondence, README §5–§7, analysis.md, stateful-semantics.md) |
| Axiom audit, no `sorry`, reproducible commands | **Done** (audit over all 3070 declarations; 144 ledger theorems named, every M4 theorem among them) |
| Formal CI passes | Checked after push (see the commit's workflow run) |
| Portable IR proposal | **Done**, proposal only: [proposals/portable-ir.md](proposals/portable-ir.md). Not implemented |
| Remaining | W1 for policies; the witness search; the OCaml transition walk; R1–R5, H1–H9, C12–C15; analysis verdicts in conformance |
