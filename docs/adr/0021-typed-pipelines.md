# ADR 0021 — Typed stateful pipelines (investigation)

Status: **proposed / experimental** (2026-12-30)

## Context
`Compose` gives every component the same candidates and pairs their outputs. Flows in which one stateful stage's output is the next stage's input (admission, then packing; gating, then scheduling) have no stateful composition today.

## Decision (for now)
- Investigate, without changing the library.
- A prototype in `test/pipeline_sketch.ml` defines stages `'i -> 'o` over memory with deltas, plus `>>>`, `arr`, `of_stateful` and `both_seq`, and tests three laws:
  - PL1: associativity, errors included;
  - PL2: `arr` laws;
  - PL3: `both_seq` coincides with `Compose.seq`, so the current semantics is a special case.
- [pipelines.md](../pipelines.md) records the open questions: validation of arbitrary `arr` stages, parallel stages, events, atomicity across stages, and units on data edges.

## Consequences
- `Compose` is unchanged and remains the composition semantics.
- A library `Pipeline` module is deferred until validation and atomicity are designed. Both affect what a compiler may assume.
