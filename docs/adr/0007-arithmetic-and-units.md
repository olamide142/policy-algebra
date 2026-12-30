# ADR 0007 — Multiplication, division and a unit algebra

Status: accepted (2026-12-30)

## Context
After Phase 5b, multiplication and division were the most common missing capability in the benchmark ([generality.md](../generality.md)): retry with backoff, autoscaling, PID and congestion control need them. Units were compared by name only, so a product such as `elapsed × rate` (ticks times tokens per tick) had no unit at all. ADR 0006 avoided multiplication for exactly this reason.

## Decisions

1. **Units form a free abelian group over named base units.**
   - `Value.Measure` gains `Product of (string * int) list`.
   - A unit's canonical form is a sorted map from base unit to nonzero exponent. Equality is equality of canonical forms, so `Named "tick"` and `Product [("tick", 1)]` are the same unit, and `Unitless` is the identity.
   - `Measure.mul`, `div` and `per` build derived units, e.g. `per token tick`.
   - Existing `Unitless` / `Named` declarations are unchanged.

2. **Unit rules.**
   - `add`, `sub`, `min_`, `max_` and comparisons require equal units; a literal adopts its partner's (unchanged).
   - `mul` multiplies units and the divisions divide them. Here a literal is a dimensionless scalar: `2 × delay` has unit tick, and `1000 / x` has the inverse of `x`'s unit.
   - Transition targets and packing budgets are checked against the derived unit.

3. **Division rounds explicitly.** `div_floor` rounds toward −∞ and `div_ceil` toward +∞. There is no truncating division: truncation rounds negative quotients the other way, which is a common source of policy bugs. Policies such as HPA (`ceil`) and bucket sizing need a named rounding.

4. **Failures are typed.**
   - `mul` is checked; overflow is `Error.Overflow`.
   - A zero divisor is the new `Error.Division_by_zero`, tested before anything else. `min_int / −1` is `Overflow`.
   - Like every other evaluation error, these stop evaluation; nothing wraps.

## Not decided (deferred)
- **Fixed-point and rationals** (since decided by [ADR 0022](0022-exact-arithmetic.md)). Scaled integers can already be expressed by declaring the scale as a unit, such as `millicpu`, and by choosing a rounding. A dedicated fixed-point or rational type, with exact `a × b / c` (a wide intermediate), is deferred until a policy needs precision that `int64` with explicit rounding cannot give.
- **Unit conversion** between different base units (seconds and milliseconds): there is none; declare one base unit per dimension.
- **Instants vs durations:** both remain plain units, so `now + now` type-checks. An affine distinction is a possible later refinement.
- **Powers and shifts:** exponential backoff is expressed by doubling a memory register each step, so no `pow` is needed yet.

## Consequences
- **Newly expressible:**
  - token-bucket rate limiting, with the refill checked as `tick × token/tick = token` (`examples/token_bucket.ml`);
  - retry with capped exponential backoff (`examples/retry_backoff.ml`);
  - the HPA scaling rule, written as a ranking by shortfall over candidate replica counts (`examples/autoscaler.ml`).
- **Laws:** M1–M2 and D1–D3 compare against independent definitions, U1 states the group laws, and TB1–TB2, RB1 and AS1 hold for the examples.
