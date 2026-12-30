import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Pow

/-!
# M2 · Checked integer arithmetic, rounding and fixed-point rescaling

Model of `lib/value.ml` (`checked_add`, `checked_sub`, `checked_mul`,
`floor_div`, `ceil_div`, `mul_div`), `lib/wide.ml` (`div_round`) and
`lib/expr.ml` (`compute`). Specification: `docs/exact-arithmetic.md` §1.

Integers are mathematical integers (`ℤ`). A 64-bit value is an integer in
`[minI, maxI]` (`Fits`). Every operation computes its exact result and then
checks it (`fit`). This is the specification. The OCaml code implements it
with wrapping 64-bit operations, explicit overflow tests and 128-bit `Wide`
arithmetic; those algorithms are **not** modelled here. That they compute
this specification is tested, not proved: by the OCaml oracle tests and by
the cross-language conformance tests (`docs/formal/conformance.md`).
-/

namespace PolicyAlgebra

/-- `Int64.min_int`. -/
def minI : ℤ := -2 ^ 63

/-- `Int64.max_int`. -/
def maxI : ℤ := 2 ^ 63 - 1

/-- `x` is a signed 64-bit integer. -/
def Fits (x : ℤ) : Prop := minI ≤ x ∧ x ≤ maxI

instance (x : ℤ) : Decidable (Fits x) := by unfold Fits; infer_instance

theorem minI_eq : minI = -9223372036854775808 := by norm_num [minI]
theorem maxI_eq : maxI = 9223372036854775807 := by norm_num [maxI]

theorem fits_iff (x : ℤ) : Fits x ↔ -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 := by
  rw [Fits, minI_eq, maxI_eq]

/-- Arithmetic failures (`Error.Overflow`, `Error.Division_by_zero`). -/
inductive AErr
  | overflow
  | divZero
  deriving DecidableEq, Repr

/-- Check an exact result: it is the result if it fits, `Overflow` otherwise. -/
def fit (x : ℤ) : Except AErr ℤ := if Fits x then .ok x else .error .overflow

theorem fit_ok {x v : ℤ} : fit x = .ok v ↔ Fits x ∧ v = x := by
  unfold fit; split_ifs with h <;> simp [h, eq_comm]

theorem fit_error {x : ℤ} {e : AErr} : fit x = .error e ↔ ¬ Fits x ∧ e = .overflow := by
  unfold fit; split_ifs with h <;> simp [h, eq_comm]

/-! ## Rounding (`Value.rounding`, `Wide.div_round`) -/

/-- `Floor | Ceil | Half_even`. -/
inductive Rounding
  | floor
  | ceil
  | halfEven
  deriving DecidableEq, Repr

/-- Round a rational to an integer. Half-even rounds a tie to the even
neighbour; `Wide.div_round` does this on magnitudes, which is the same
function (checked by the conformance tests and by `roundQ_halfEven_examples`). -/
def roundQ : Rounding → ℚ → ℤ
  | .floor, q => ⌊q⌋
  | .ceil, q => ⌈q⌉
  | .halfEven, q =>
      if q - ⌊q⌋ < 1 / 2 then ⌊q⌋
      else if 1 / 2 < q - ⌊q⌋ then ⌊q⌋ + 1
      else if ⌊q⌋ % 2 = 0 then ⌊q⌋ else ⌊q⌋ + 1

theorem floor_le_roundQ (r : Rounding) (q : ℚ) : ⌊q⌋ ≤ roundQ r q := by
  cases r
  · exact le_rfl
  · exact Int.floor_le_ceil q
  · simp only [roundQ]; split_ifs <;> omega

theorem roundQ_le_floor_add_one (r : Rounding) (q : ℚ) : roundQ r q ≤ ⌊q⌋ + 1 := by
  cases r
  · show ⌊q⌋ ≤ ⌊q⌋ + 1; omega
  · exact Int.ceil_le_floor_add_one q
  · simp only [roundQ]; split_ifs <;> omega

theorem roundQ_le_ceil (r : Rounding) (q : ℚ) : roundQ r q ≤ ⌈q⌉ := by
  cases r
  · exact Int.floor_le_ceil q
  · exact le_rfl
  · simp only [roundQ]
    split_ifs with h1 h2 h3
    · exact Int.floor_le_ceil q
    · have : (⌊q⌋ : ℚ) < q := by linarith
      have := Int.lt_ceil.mpr this
      omega
    · exact Int.floor_le_ceil q
    · have : (⌊q⌋ : ℚ) < q := by linarith
      have := Int.lt_ceil.mpr this
      omega

/-- Every rounding is monotone (non-decreasing). -/
theorem roundQ_mono (r : Rounding) {q q' : ℚ} (h : q ≤ q') : roundQ r q ≤ roundQ r q' := by
  cases r
  · exact Int.floor_mono h
  · exact Int.ceil_mono h
  · have hf : ⌊q⌋ ≤ ⌊q'⌋ := Int.floor_mono h
    rcases lt_or_eq_of_le hf with hlt | heq
    · have := roundQ_le_floor_add_one .halfEven q
      have := floor_le_roundQ .halfEven q'
      omega
    · simp only [roundQ]
      rw [← heq]
      have hr : q - ⌊q⌋ ≤ q' - ⌊q⌋ := by linarith
      split_ifs <;> first | omega | (exfalso; linarith)

theorem roundQ_intCast (r : Rounding) (n : ℤ) : roundQ r n = n := by
  cases r <;> simp [roundQ]

/-- A rounding lies between the floor and the ceiling. -/
theorem roundQ_between (r : Rounding) {q : ℚ} {lo hi : ℤ} (hlo : (lo : ℚ) ≤ q)
    (hhi : q ≤ hi) : lo ≤ roundQ r q ∧ roundQ r q ≤ hi := by
  constructor
  · have := floor_le_roundQ r q
    have := Int.le_floor.mpr hlo
    omega
  · have := roundQ_le_ceil r q
    have := Int.ceil_le.mpr hhi
    omega

/-! ## Checked integer operations (`Expr.compute`) -/

/-- `Add | Sub | Min | Max | Mul | Div_floor | Div_ceil`. -/
inductive Arith
  | add
  | sub
  | min
  | max
  | mul
  | divFloor
  | divCeil
  deriving DecidableEq, Repr

/-- The exact quotient `x / y` rounded by `r` (`y ≠ 0`). -/
def divRound (r : Rounding) (x y : ℤ) : ℤ := roundQ r ((x : ℚ) / y)

/-- `Expr.compute`: the divisor is tested first, then the exact result is
checked. -/
def compute : Arith → ℤ → ℤ → Except AErr ℤ
  | .add, x, y => fit (x + y)
  | .sub, x, y => fit (x - y)
  | .mul, x, y => fit (x * y)
  | .divFloor, x, y => if y = 0 then .error .divZero else fit (divRound .floor x y)
  | .divCeil, x, y => if y = 0 then .error .divZero else fit (divRound .ceil x y)
  | .min, x, y => .ok (min x y)
  | .max, x, y => .ok (max x y)

/-- The exact (unchecked) result of an operation, when it is defined. -/
def exact : Arith → ℤ → ℤ → Option ℤ
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .divFloor, x, y => if y = 0 then none else some (divRound .floor x y)
  | .divCeil, x, y => if y = 0 then none else some (divRound .ceil x y)
  | .min, x, y => some (min x y)
  | .max, x, y => some (max x y)

/-- `compute` is `exact` followed by `fit`, or a division by zero. -/
theorem compute_eq (op : Arith) (x y : ℤ) (hx : Fits x) (hy : Fits y) :
    compute op x y =
      match exact op x y with
      | some v => fit v
      | none => .error .divZero := by
  cases op <;> simp only [compute, exact]
  all_goals first
    | (split_ifs <;> rfl)
    | (unfold fit
       have h1 : Fits (min x y) := ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩
       have h2 : Fits (max x y) := ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩
       simp [h1, h2])

/-- A successful operation's result is a 64-bit value. -/
theorem compute_fits {op : Arith} {x y v : ℤ} (hx : Fits x) (hy : Fits y)
    (h : compute op x y = .ok v) : Fits v := by
  cases op <;> simp only [compute] at h
  all_goals first
    | (rw [fit_ok] at h; rw [h.2]; exact h.1)
    | (split_ifs at h; rw [fit_ok] at h; rw [h.2]; exact h.1)
    | (cases h; exact ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩)
    | (cases h; exact ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩)

/-! ## Fixed-point rescaling (`Value.mul_div`) -/

/-- `mul_div r a b c = r(a·b / c)`, with `a·b` exact. -/
def mulDiv (r : Rounding) (a b c : ℤ) : Except AErr ℤ :=
  if c = 0 then .error .divZero else fit (divRound r (a * b) c)

/-- **FX2.** `mul_div` refines multiply-then-divide (floor). -/
theorem fx2_floor {a b c p q : ℤ} (h1 : compute .mul a b = .ok p)
    (h2 : compute .divFloor p c = .ok q) : mulDiv .floor a b c = .ok q := by
  simp only [compute, fit_ok] at h1
  obtain ⟨-, rfl⟩ := h1
  simpa [mulDiv, compute] using h2

/-- **FX2.** `mul_div` refines multiply-then-divide (ceiling). -/
theorem fx2_ceil {a b c p q : ℤ} (h1 : compute .mul a b = .ok p)
    (h2 : compute .divCeil p c = .ok q) : mulDiv .ceil a b c = .ok q := by
  simp only [compute, fit_ok] at h1
  obtain ⟨-, rfl⟩ := h1
  simpa [mulDiv, compute] using h2

/-- **FX3** (counterexample). `mul_div` succeeds where multiply-then-divide
overflows: `2^62 · 4 / 8`. -/
theorem fx3 : compute .mul (2 ^ 62) 4 = .error .overflow ∧
    mulDiv .floor (2 ^ 62) 4 8 = .ok (2 ^ 61) := by
  constructor
  · simp only [compute, fit_error, fits_iff]; norm_num
  · simp only [mulDiv, divRound, roundQ]; norm_num
    rw [fit_ok, fits_iff]; norm_num

/-! ## The bounds `Wide` relies on (law W) -/

theorem abs_le_of_fits {x : ℤ} (h : Fits x) : |x| ≤ 2 ^ 63 := by
  rw [fits_iff] at h; rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- **W.** A product of two 64-bit integers has magnitude at most `2^126`. -/
theorem wide_mul_bound {a b : ℤ} (ha : Fits a) (hb : Fits b) : |a * b| ≤ 2 ^ 126 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 2 ^ 63 * 2 ^ 63 :=
        mul_le_mul (abs_le_of_fits ha) (abs_le_of_fits hb) (abs_nonneg _) (by positivity)
    _ = 2 ^ 126 := by norm_num

/-- A product of a 64-bit integer and a positive 64-bit denominator. -/
theorem wide_mul_den_bound {a b : ℤ} (ha : Fits a) (hb : 0 < b) (hb' : b ≤ maxI) :
    |a * b| ≤ 2 ^ 63 * (2 ^ 63 - 1) := by
  rw [abs_mul, abs_of_pos hb]
  have := abs_le_of_fits ha
  calc |a| * b ≤ 2 ^ 63 * b := mul_le_mul_of_nonneg_right this hb.le
    _ ≤ 2 ^ 63 * (2 ^ 63 - 1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); simpa [maxI] using hb'

/-- **W** (as `Wide` uses it). A cross sum `n₁·d₂ + n₂·d₁` with positive
64-bit denominators has magnitude below `2^127`.

The documentation's unconditioned form ("a sum of two products of 64-bit
integers is below `2^127`") is false: see `wide_cross_bound_unconditioned`.
Every use in the library multiplies by a denominator, so this is the form
`Value.Q` relies on. -/
theorem wide_cross_bound {a b c d : ℤ} (ha : Fits a) (hb : 0 < b) (hb' : b ≤ maxI)
    (hc : Fits c) (hd : 0 < d) (hd' : d ≤ maxI) : |a * b + c * d| < 2 ^ 127 := by
  calc |a * b + c * d| ≤ |a * b| + |c * d| := abs_add_le _ _
    _ ≤ 2 ^ 63 * (2 ^ 63 - 1) + 2 ^ 63 * (2 ^ 63 - 1) :=
        add_le_add (wide_mul_den_bound ha hb hb') (wide_mul_den_bound hc hd hd')
    _ < 2 ^ 127 := by norm_num

/-- Counterexample to the unconditioned form of W: four `min_int` factors. -/
theorem wide_cross_bound_unconditioned :
    Fits minI ∧ |minI * minI + minI * minI| = 2 ^ 127 := by
  constructor
  · rw [fits_iff, minI_eq]; norm_num
  · rw [minI_eq]; norm_num

/-! ## Boundary cases -/

theorem div_min_int_neg_one :
    compute .divFloor minI (-1) = .error .overflow ∧
    compute .divCeil minI (-1) = .error .overflow := by
  have h : ¬ Fits 9223372036854775808 := by rw [fits_iff]; norm_num
  simp only [compute, divRound, roundQ, minI]; norm_num
  rw [fit_error]; exact ⟨h, rfl⟩

theorem div_by_zero_first (x : ℤ) (op : Arith) (h : op = .divFloor ∨ op = .divCeil) :
    compute op x 0 = .error .divZero := by
  rcases h with rfl | rfl <;> simp [compute]

theorem add_max_one : compute .add maxI 1 = .error .overflow := by
  simp only [compute, maxI]; rw [fit_error, fits_iff]; norm_num

theorem sub_min_one : compute .sub minI 1 = .error .overflow := by
  simp only [compute, minI]; rw [fit_error, fits_iff]; norm_num

theorem mul_min_neg_one : compute .mul minI (-1) = .error .overflow := by
  simp only [compute, minI]; rw [fit_error, fits_iff]; norm_num

theorem roundQ_halfEven_examples :
    roundQ .halfEven (5 / 2) = 2 ∧ roundQ .halfEven (7 / 2) = 4 ∧
    roundQ .halfEven (-5 / 2) = -2 ∧ roundQ .halfEven (-7 / 2) = -4 ∧
    roundQ .halfEven (-23 / 10) = -2 ∧ roundQ .halfEven (27 / 10) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [roundQ] <;> norm_num [Int.floor_eq_iff]

end PolicyAlgebra
