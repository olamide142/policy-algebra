# Exact arithmetic: rationals and fixed-point rescaling

Decision record: [ADR 0022](adr/0022-exact-arithmetic.md). Implementation: `lib/wide.ml`, `Value.mul_div`, `Value.Q`, `Expr.Rat`, `Expr.mul_div`, `Policy.asc_rat`. Tests: `test/rational_tests.ml`. Evidence labels as in [stateful-semantics.md](stateful-semantics.md) §0. **Nothing here is machine-checked.**

## 1. Semantics

Let `ℤ₆₄ = [−2⁶³, 2⁶³ − 1]` and let `fit(x) = x` if `x ∈ ℤ₆₄`, otherwise `Overflow`. Let `ρ` be a rounding: `⌊·⌋`, `⌈·⌉`, or round-half-even.

```text
mul_div ρ a b c   = Division_by_zero                        if c = 0
                  = fit(ρ(a·b / c))                         otherwise   (a·b computed exactly)

A rational is a pair (n, d) with d > 0 and gcd(|n|, d) = 1, denoting n/d.
lowest(x) for x ∈ ℚ is its unique such pair, if both components fit; otherwise Overflow.

ratio a b         = Division_by_zero if b = 0, else lowest(a / b)
x ⊕ y             = lowest(x ⊕ y), for ⊕ ∈ {+, −, ×}           (exact in ℚ)
x ÷ y             = Division_by_zero if y = 0, else lowest(x / y)
min, max          = by the order of ℚ; cannot fail
x ⋈ y             = the order of ℚ; cannot fail
round ρ x         = ρ(x); cannot fail
```

Operands are evaluated left to right. The first error is the result, and a zero divisor is detected only after all operands have been evaluated.

## 2. Laws

| # | Law | Relation | Evidence |
|---|---|---|---|
| W | `Wide` never overflows on its uses: a product of two 64-bit integers has magnitude `≤ 2¹²⁶`, and a sum of two such products `< 2¹²⁷` | | Proof (bounds); Test W1, W2 against the oracle |
| FX1 | `mul_div` is the exactly rounded quotient, and fails exactly as §1 says | | Test FX1 (oracle) |
| FX2 | `mul_div` refines multiply-then-divide: if `mul a b` and then `div_floor _ c` succeed, `mul_div Floor a b c` succeeds with the same value (likewise `Ceil`) | refinement | Proof (`a·b` fits, so both compute `⌊a·b / c⌋`); Test FX2 |
| FX3 | `mul_div` can succeed when multiply-then-divide overflows | | Test FX3 |
| Q0 | Every value has one representation, so `equal` is numeric equality | | Proof (lowest terms with a positive denominator are unique) |
| Q1–Q2 | `make`, `+`, `−`, `×`, `÷` are exact, failing only when the reduced result does not fit | | Test Q1, Q2 (oracle) |
| Q3 | `compare` is the order of ℚ: total, exact, never fails | | Proof (`d₁, d₂ > 0`, so `n₁/d₁ < n₂/d₂ ⟺ n₁d₂ < n₂d₁`, computed exactly in `Wide`); Test Q3 |
| Q4 | `round ρ x` never fails, and lies between 0 and the numerator | | Proof (comment on `Value.Q.round`); Test Q4 |
| Q5a | `x + y ≡ y + x`, `x × y ≡ y × x`, failures included | ≡ | Proof (the exact result is symmetric, and `lowest` is a function of it) |
| Q5b | associativity of `+` and `×`, and distributivity | ≈s, equal values | Proof (each side, when it succeeds, is the exact field value); Test Q5 |
| C16 | associativity is not `≡`: `(max + 1) + (−1)` fails, while `max + (1 + (−1))` succeeds | | Test C16 |
| RK0 | Integer rankings are unchanged by rational keys: `n/1 < m/1 ⟺ n < m` | ≡ | Proof; the whole earlier test suite passes unchanged |
| RK1 | Ranking by a rational key is the order of ℚ, then the ID | | Test RK1 (oracle) |
| C17 | Ranking by a rounded share `⌊1000·a / b⌋` can tie candidates whose exact shares differ (`1/3` and `333/1000`) | | Test C17 |
| U3 | Rational units follow the integer rules | | Test U3 |
| DRF1 | DRF on `⟨9 CPU, 18 GB⟩` with tasks `⟨1, 4⟩` (A) and `⟨3, 1⟩` (B) launches A, B, A, B, A | | Test DRF1 (the paper's example) |
| DRF2 | `examples/drf.ml` agrees with a reference DRF implementation | | Test DRF2 |

**The oracle.** `Big` in `test/rational_tests.ml` is an unbounded signed integer in base-10000 decimal limbs. It uses schoolbook multiplication, long division by binary search for each digit, and Euclid's gcd. It shares neither representation nor algorithms with `Wide`. Values are converted through decimal strings (`Int64.to_string`), so the conversions are independent too.

**Mutation testing.** I introduced 21 single-point faults: carries, signs, rounding, reduction, sign normalization, comparison, min/max, the representation edge `2⁶³`, ranking direction, units, error classification, gcd, the division step, and the DRF key. Each was caught by at least one test. One was caught only after Q3 was strengthened to check `min` and `max` against the oracle.

## 3. What this does not establish
- Overflow freedom for particular policies: that is the range analysis ([analysis.md](analysis.md), ADR 0023).
- Correctness of the oracle: it is a second implementation, not a proof.
- Performance: none is claimed.
