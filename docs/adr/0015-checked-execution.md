# ADR 0015 — Validation before every execution entry point

Status: accepted (2026-12-30)

## Context
`Eval.run` and `Stateful.step` already required abstract checked values. `Transition.apply` / `delta` and `Compose.step` / `react` accepted raw values, so a composition with a shared random stream, or a transition with a unit error, could run without validation.

## Decision
- `Transition.checked` is abstract and returned only by `Transition.check`; `Transition.delta` and `Transition.apply` take it.
- `Compose.checked` is abstract and returned only by `Compose.check`; `Compose.step`, `step_delta` and `react` take it.
- `Stateful.check` validates its transitions with `Transition.check` and stores the checked forms.
- `Compose.check` reports shared streams and schema-name conflicts across components.

## Consequences
- Every execution entry point (`Eval.run`, `Stateful.step` / `simulate` / `react`, `Transition.apply` / `delta`, `Compose.step` / `step_delta` / `react`) is reachable only through a check. This is enforced by types: compile-fail tests `transition_unchecked.ml` and `compose_unchecked.ml`.
- The raw constructors stay inspectable (`private` types), so analyses and rewrites (`Compose.seq_to_par`) work on unchecked values. Their results must be checked again before they run.
