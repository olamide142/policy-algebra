# ADR 0022 — Exact rationals and fixed-point rescaling

Status: accepted (2026-12-30)

## Context
ADR 0007 deferred fixed-point and rational arithmetic "until a policy needs precision that `int64` with explicit rounding cannot give". Two needs have arrived:
- **Fair share** ([generality.md](../generality.md)) compares shares `used / capacity` across users. Rounded shares such as `⌊1000·used / capacity⌋` tie users whose exact shares differ (counterexample C17), and the tie-break then decides allocations the fairness rule does not.
- **Fixed-point gains** (PID, autoscaling) compute `x · k / scale`. Multiplying first can overflow even when the result fits. Dividing first loses precision.

The roadmap's constraints:
- the semantics must be exact and specified bit for bit, so a later IR can reproduce it;
- there must be no new dependency (an arbitrary-precision library would be one);
- integer policies must keep their meaning.

## Decision
1. **A wide intermediate, not wide values.** `Wide` provides exact signed integers of up to 127 bits of magnitude: sign and magnitude over two unsigned 64-bit words, with a 64×64→128 product, binary long division and Stein's gcd.
   - It is used only for intermediate results. Every value a policy sees is still 64-bit.
   - It is written for clarity. A backend may use native 128-bit arithmetic, provided its results are the same.
2. **`mul_div ~rounding a b c`** is `a·b / c`, rounded as named, with the product formed exactly. It fails only on a zero divisor or a result that does not fit. This is the fixed-point rescaling primitive.
3. **Exact rationals `Value.Q`.**
   - Representation: 64-bit numerator and denominator, always in lowest terms with a positive denominator, so equal values have equal representations.
   - Arithmetic computes the exact result in `Wide`, then reduces it. It fails (`Overflow`) only if the *reduced* result does not fit.
   - Comparison cross-multiplies in `Wide`; it is exact and cannot fail.
   - Rationals are an expression type (`Expr.Rat`) built from integers. They leave the rational world only through an explicit `Rat.round`, which cannot fail.
   - There are no rational features or memory cells yet.
4. **Rounding is always named:** `Floor`, `Ceil` or `Half_even`. Half-even (banker's rounding) is the unbiased choice for repeated fixed-point rescaling. Truncation is still not offered (ADR 0007).
5. **Units** follow the integer rules: `ratio a b` has `unit a / unit b`, the additive operators and comparisons require equal units, and `mul_div a b c` has `unit a · unit b / unit c`.
6. **Rank keys are rationals.**
   - `Policy.asc e` stores the integer key `e` as `e/1`, and `asc_rat` / `desc_rat` take rational keys.
   - `Ranked` compares keys with `Q.compare`. Its order on integers is unchanged: `n/1 < m/1` iff `n < m`.
   - An integer key prints as itself, so traces and printed policies are unchanged.

## Consequences
- **Newly expressible:** dominant resource fairness by progressive filling, as a stateful policy (`examples/drf.ml`). It reproduces the DRF paper's example and agrees with a reference implementation (DRF1, DRF2).
- **Laws and evidence:** [exact-arithmetic.md](../exact-arithmetic.md). Every operation is tested against an independent decimal bignum oracle. Field laws hold as `≈s` (on values where both sides succeed), not `≡`, because an intermediate can overflow (C16). Commutativity holds as `≡`.
- **Cost:** rational operations and keys are slower than `int64` (a gcd per operation). Nothing is optimized here; a backend may optimize only behind the exact specification.

## Not decided (deferred)
- Rational-valued features, memory cells and decision outputs.
- An interval analysis over contracts' ranges that proves the absence of `Overflow` (feature-contracts.md). It is the next step for compilation and needs these exact semantics first.
- Decimal fixed-point types with the scale in the type (`Fixed of scale`); scales remain units for now (ADR 0007).
