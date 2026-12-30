# ADR 0009 — Numeric decisions

Status: accepted (2026-12-30)

## Context
Every decision so far is a selection, allocation or verdict over candidates. Some benchmark policies decide a *quantity*: a PID controller's output, or an autoscaler's replica count. After ADR 0007 (arithmetic, units) and ADR 0006 (state), the only thing PID lacked was a way to output a number ([generality.md](../generality.md)).

## Decisions

1. **One new constructor, `Compute : ('s, int64) Expr.ctx -> ('s, 'a, int64) Policy.t`.** It evaluates a context expression, which reads the snapshot (and, in a stateful policy, memory), and ignores its input.
   - The expression is snapshot-scoped, so a numeric decision cannot depend on an individual candidate. Aggregates over candidates (sum, count, min) are a separate question, deferred below.
   - `Check` validates its units. `Inspect` prints `compute(e)`. `Eval` traces `Computed`.

2. **Transitions can read the number.** `Outcome.of_number` summarizes a numeric decision: no candidates, accepted, and the value. `Env.output ~measure ()` reads the value in a transition, with a declared unit.

3. **Fixed-point is a convention, not a type.** PID gains are integers in thousandths, with derived units such as `power/level`. The sum is divided by the dimensionless literal 1000, with explicit floor rounding. ADR 0007's deferral of a fixed-point type stands.

4. **No rewrite for `compute`.** `p >>> compute e ≡ compute e` holds only when `p` is total (law N1). When `p` can fail, its error is still reported (counterexample C8), so removing `p` is not a valid rewrite in general.

## Deferred
- **Aggregates over candidates** (`count`, `sum e`, `min e`) as numeric decisions. They would also give aggregate guards such as "at least k selected", needed by quorum selection.
- **Vector outputs** (several numbers, for multi-actuator control).

## Consequences
- **Now expressible:** PID, with anti-windup and output clamping, as a stateful numeric policy (`examples/pid.ml`; laws PID1, PID2). Every term's unit is checked.
- **Autoscaling:** the HPA rule can now also be written as a number (`Autoscaler.compute_policy`). Law AS2 shows it agrees with the ranking form.
