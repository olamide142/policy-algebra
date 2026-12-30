# ADR 0018 — Units across decisions, outcomes and memory

Status: accepted (2026-12-30)

## Context
Units were checked inside expressions and on memory writes. A numeric decision's unit was not carried to the transition: `Env.output ~measure` declared whatever unit the adapter wrote. So `compute 42` (dimensionless) could be read as power and stored in a power register (U2).

## Decision
- `Check.output_measure` gives the unit of a numeric decision:
  - `compute e` has `e`'s unit; a bare literal is dimensionless;
  - an aggregate has its unit (count is dimensionless; sum, min and max have their expression's unit);
  - `p >>> q` has `q`'s unit;
  - `if_` has the branches' common unit.
  - Otherwise it is `None`.
- `Check.policy` rejects `if_` branches whose numeric outputs have different units.
- `Stateful.check` rejects every `Env.output ~measure:u` read where `u` is not the decision's output unit, including when the decision has no numeric output (`Output_unit_mismatch`).

## Consequences
- A unit now survives decision → outcome → transition → memory → the next decision's memory read, checked at validation time.
- **Not covered:** `observe` is adapter code, and a summarizer that rescales a number relabels it unseen (assumption A5). Runtime outcomes carry no unit. The pipeline investigation (ADR 0021) notes the same gap on data edges.
