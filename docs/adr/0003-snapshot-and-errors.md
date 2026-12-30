# ADR 0003 — Snapshot, identity, evaluation order and errors

Status: accepted (2026-12-30)

## Decisions

- **Snapshot.** Evaluation is pure relative to an immutable snapshot value and input collection. The interpreter mutates nothing, reads no clock, uses no randomness or global state, and only proposes.
- **Identity.** Candidates carry opaque string IDs, unique within a collection (`Candidate_set.of_list` rejects duplicates with `Duplicate_id`, reporting the first repeat in input order). ID order is byte-wise `String.compare`.
- **Total order.** Every ranking compares keys lexicographically and then ID ascending. A ranking with no keys orders by ID (README §7.2 left this open; ID order was recommended).
- **Evaluation order.** Pipeline stages left to right; candidates in collection order; expression operands left to right; `and_`/`or_` short-circuit. Rank keys are evaluated once per candidate before sorting. Every packing cost is evaluated, even when a candidate cannot fit.
- **Errors are fail-fast during evaluation** (the first error is returned) and **exhaustive during checking** (all structural errors are returned).
- **Error taxonomy (`Error.t`).** `Duplicate_id`, `Missing_feature` (candidate or snapshot), `Negative_cost`, `Negative_budget`, `Invalid_parameter`, `Unit_mismatch`, `Feature_conflict`. Overflow is not yet a variant because the MVP has no arithmetic that can overflow: ranking never negates or subtracts, and packing subtracts only `cost <= remaining`.
- **Empty is success.** An empty filter result, selection or allocation is a valid decision, never an error. Turning it into an abstention is an adapter's choice.
- **Missing values are errors.** A getter returning `None` is `Missing_feature`; missing values are never defaulted.
- **Diagnostics are separate.** `Eval.run_traced` returns the steps alongside the decision. Tests of semantics compare decisions, never traces.
