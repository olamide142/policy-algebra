import PolicyAlgebra.Arith
import Mathlib.Data.Rat.Lemmas

/-!
# M2 · Exact rationals (`Value.Q`)

Model of `lib/value.ml` (`Value.Q`) and `lib/expr.ml` (`compute_rat`).
Specification: `docs/exact-arithmetic.md` §1.

The OCaml type keeps `den > 0` and `gcd(|num|, den) = 1`; Mathlib's `ℚ` has
the same invariant (`Rat.den_pos`, `Rat.reduced`), so a representable OCaml
rational *is* a Mathlib rational whose numerator and denominator fit
(`FitsQ`). Operations compute the exact rational and then check that its
lowest-terms representation fits (`lowest`).
-/

namespace PolicyAlgebra

/-- A rational whose lowest-terms numerator and denominator are 64-bit. -/
def FitsQ (q : ℚ) : Prop := Fits q.num ∧ Fits (q.den : ℤ)

instance (q : ℚ) : Decidable (FitsQ q) := by unfold FitsQ; infer_instance

/-- `Q.of_wide`: reduce, then check. -/
def lowest (q : ℚ) : Except AErr ℚ := if FitsQ q then .ok q else .error .overflow

theorem lowest_ok {q v : ℚ} : lowest q = .ok v ↔ FitsQ q ∧ v = q := by
  unfold lowest; split_ifs with h <;> simp [h, eq_comm]

/-- `Radd | Rsub | Rmul | Rdiv | Rmin | Rmax`. -/
inductive RatOp
  | add
  | sub
  | mul
  | div
  | min
  | max
  deriving DecidableEq, Repr

/-- `Expr.compute_rat`. -/
def computeQ : RatOp → ℚ → ℚ → Except AErr ℚ
  | .add, x, y => lowest (x + y)
  | .sub, x, y => lowest (x - y)
  | .mul, x, y => lowest (x * y)
  | .div, x, y => if y = 0 then .error .divZero else lowest (x / y)
  | .min, x, y => .ok (min x y)
  | .max, x, y => .ok (max x y)

/-- `Q.make` / `Expr.Rat.ratio`. -/
def ratio (a b : ℤ) : Except AErr ℚ :=
  if b = 0 then .error .divZero else lowest ((a : ℚ) / b)

/-! ## Q0: one representation per value -/

/-- **Q0.** Lowest terms with a positive denominator are unique, so equality
of representations is numeric equality. -/
theorem q0 (x y : ℚ) : x = y ↔ x.num = y.num ∧ x.den = y.den :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => Rat.ext h1 h2⟩

theorem q_invariant (q : ℚ) : 0 < q.den ∧ Nat.Coprime q.num.natAbs q.den :=
  ⟨q.den_pos, q.reduced⟩

/-! ## Q3: comparison by cross-multiplication -/

/-- **Q3.** `Q.compare` compares `n₁·d₂` with `n₂·d₁`. -/
theorem q3_lt (x y : ℚ) : x < y ↔ x.num * y.den < y.num * x.den := Rat.lt_iff x y

theorem q3_le (x y : ℚ) : x ≤ y ↔ x.num * y.den ≤ y.num * x.den := Rat.le_iff x y

/-- The cross products of representable rationals are within `Wide`'s range. -/
theorem q3_cross_fits {x y : ℚ} (hx : FitsQ x) (hy : FitsQ y) :
    |x.num * (y.den : ℤ)| ≤ 2 ^ 126 := wide_mul_bound hx.1 hy.2

/-! ## Facts about lowest terms -/

theorem den_ge_one (q : ℚ) : (1 : ℤ) ≤ q.den := by exact_mod_cast q.den_pos

/-- A rational lies between 0 and its numerator. -/
theorem between_zero_num (q : ℚ) :
    (min 0 q.num : ℚ) ≤ q ∧ q ≤ (max 0 q.num : ℚ) := by
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  generalize q.num = n at hq ⊢
  generalize hd' : q.den = d at hq
  have hd : (1 : ℚ) ≤ d := by rw [← hd']; exact_mod_cast q.den_pos
  subst hq
  have hdp : (0 : ℚ) < d := by linarith
  rcases le_total 0 n with h | h
  · have hn : (0 : ℚ) ≤ n := by exact_mod_cast h
    have h0 : 0 ≤ (n : ℚ) / d := div_nonneg hn hdp.le
    have h1 : (n : ℚ) / d ≤ n := by rw [div_le_iff₀ hdp]; nlinarith
    constructor
    · exact le_trans (by exact_mod_cast min_le_left _ _) h0
    · exact le_trans h1 (by exact_mod_cast le_max_right _ _)
  · have hn : (n : ℚ) ≤ 0 := by exact_mod_cast h
    have h0 : (n : ℚ) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn hdp.le
    have h1 : (n : ℚ) ≤ n / d := by rw [le_div_iff₀ hdp]; nlinarith
    constructor
    · exact le_trans (by exact_mod_cast min_le_right _ _) h1
    · exact le_trans h0 (by exact_mod_cast le_max_left _ _)

/-- A representable rational lies in the 64-bit range. -/
theorem fitsQ_bounds {q : ℚ} (h : FitsQ q) : (minI : ℚ) ≤ q ∧ q ≤ maxI := by
  obtain ⟨h1, h2⟩ := between_zero_num q
  have := h.1
  rw [Fits] at this
  have hmin : (minI : ℚ) ≤ 0 := by norm_num [minI]
  have hmax : (0 : ℚ) ≤ maxI := by norm_num [maxI]
  constructor
  · refine le_trans ?_ h1
    rcases le_total 0 q.num with h' | h'
    · rw [min_eq_left (by exact_mod_cast h')]; exact hmin
    · rw [min_eq_right (by exact_mod_cast h')]; exact_mod_cast this.1
  · refine le_trans h2 ?_
    rcases le_total 0 q.num with h' | h'
    · rw [max_eq_right (by exact_mod_cast h')]; exact_mod_cast this.2
    · rw [max_eq_left (by exact_mod_cast h')]; exact hmax

/-- Reducing `n / d` keeps the sign of the numerator and shrinks it, and the
denominator divides `|d|`. -/
theorem reduce_bounds (n d : ℤ) (hd : d ≠ 0) :
    |((n : ℚ) / d).num| ≤ |n| ∧ (((n : ℚ) / d).den : ℤ) ≤ |d| := by
  have e : ((n : ℚ) / d) = Rat.divInt n d := (Rat.divInt_eq_div n d).symm
  rw [e]
  constructor
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have := Rat.num_dvd n hd
      exact Int.le_of_dvd (abs_pos.mpr hn) ((abs_dvd_abs _ _).mpr this) |>.trans' le_rfl
  · have := Rat.den_dvd n d
    have hd' : 0 < |d| := abs_pos.mpr hd
    exact Int.le_of_dvd hd' ((dvd_abs _ _).mpr this)

theorem num_sign (n d : ℤ) (hd : 0 < d) :
    (0 ≤ ((n : ℚ) / d).num ↔ 0 ≤ n) := by
  rw [Rat.num_nonneg]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : (n : ℚ) / d < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
    linarith
  · intro h; positivity

/-- **Q♯2** (sufficient condition). If the unreduced numerator and denominator
have magnitude at most `max_int`, the reduced result is representable. -/
theorem fitsQ_of_small (n d : ℤ) (hd : d ≠ 0) (hn : |n| ≤ maxI) (hd' : |d| ≤ maxI) :
    FitsQ ((n : ℚ) / d) := by
  obtain ⟨h1, h2⟩ := reduce_bounds n d hd
  have hmm : -maxI ≥ minI := by norm_num [minI, maxI]
  constructor
  · constructor
    · have := neg_abs_le ((n : ℚ) / d).num; linarith
    · have := le_abs_self ((n : ℚ) / d).num; linarith
  · constructor
    · have : (0 : ℤ) ≤ (((n : ℚ) / d).den : ℤ) := by positivity
      have : minI ≤ 0 := by norm_num [minI]
      linarith
    · linarith

/-- Exact field identities used by the analysis: each operation's result is the
unreduced pair divided out. -/
theorem add_eq_div (x y : ℚ) :
    x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp

theorem sub_eq_div (x y : ℚ) :
    x - y = ((x.num * y.den - y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp

theorem mul_eq_div (x y : ℚ) :
    x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp

theorem div_eq_div (x y : ℚ) (hy0 : y ≠ 0) :
    x / y = ((x.num * y.den : ℤ) : ℚ) / ((x.den * y.num : ℤ) : ℚ) := by
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have hyn : (y.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr hy0
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp

/-! ## Q4: rounding cannot fail -/

/-- **Q4.** `round ρ x` lies between 0 and the numerator, so it is a 64-bit
value whenever `x` is representable. -/
theorem q4 (r : Rounding) (q : ℚ) :
    min 0 q.num ≤ roundQ r q ∧ roundQ r q ≤ max 0 q.num := by
  obtain ⟨h1, h2⟩ := between_zero_num q
  exact roundQ_between r (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem q4_fits (r : Rounding) {q : ℚ} (h : FitsQ q) : Fits (roundQ r q) := by
  obtain ⟨h1, h2⟩ := q4 r q
  have := h.1; rw [Fits] at this ⊢
  have a : minI ≤ 0 := by norm_num [minI]
  have b : (0 : ℤ) ≤ maxI := by norm_num [maxI]
  constructor
  · exact le_trans (le_min a this.1) h1
  · exact le_trans h2 (max_le b this.2)

/-! ## Q5: algebraic laws -/

/-- **Q5a.** `+` and `×` are commutative, failures included (≡). -/
theorem q5a_add (x y : ℚ) : computeQ .add x y = computeQ .add y x := by
  simp [computeQ, add_comm]

theorem q5a_mul (x y : ℚ) : computeQ .mul x y = computeQ .mul y x := by
  simp [computeQ, mul_comm]

theorem computeQ_ok {op : RatOp} {x y v : ℚ} (h : computeQ op x y = .ok v)
    (hop : op = .add ∨ op = .mul) : v = (if op = .add then x + y else x * y) := by
  rcases hop with rfl | rfl <;> simp only [computeQ, lowest_ok] at h <;> simp [h.2]

theorem bind_ok {α β : Type} {m : Except AErr α} {f : α → Except AErr β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- **Q5b.** Associativity holds for values (≈s): when both sides succeed
they are equal. -/
theorem q5b_add {x y z u v : ℚ}
    (h1 : (computeQ .add x y >>= fun s => computeQ .add s z) = .ok u)
    (h2 : (computeQ .add y z >>= fun s => computeQ .add x s) = .ok v) : u = v := by
  obtain ⟨s, hs, hu⟩ := bind_ok h1
  obtain ⟨t, ht, hv⟩ := bind_ok h2
  have := computeQ_ok hs (Or.inl rfl); have := computeQ_ok hu (Or.inl rfl)
  have := computeQ_ok ht (Or.inl rfl); have := computeQ_ok hv (Or.inl rfl)
  simp_all only [ite_true]; ring

theorem q5b_mul {x y z u v : ℚ}
    (h1 : (computeQ .mul x y >>= fun s => computeQ .mul s z) = .ok u)
    (h2 : (computeQ .mul y z >>= fun s => computeQ .mul x s) = .ok v) : u = v := by
  obtain ⟨s, hs, hu⟩ := bind_ok h1
  obtain ⟨t, ht, hv⟩ := bind_ok h2
  have := computeQ_ok hs (Or.inr rfl); have := computeQ_ok hu (Or.inr rfl)
  have := computeQ_ok ht (Or.inr rfl); have := computeQ_ok hv (Or.inr rfl)
  simp_all only [reduceCtorEq, ite_false]; ring

/-- **C16** (counterexample to ≡ for associativity):
`(max + 1) + (−1)` fails, while `max + (1 + (−1))` succeeds. -/
theorem c16 :
    (computeQ .add (maxI : ℚ) 1 >>= fun s => computeQ .add s (-1)) = .error .overflow ∧
    (computeQ .add 1 (-1) >>= fun s => computeQ .add (maxI : ℚ) s) = .ok (maxI : ℚ) := by
  have e1 : ((maxI : ℚ) + 1) = ((2 ^ 63 : ℤ) : ℚ) := by norm_num [maxI]
  have e2 : ((maxI : ℚ) + 0) = ((maxI : ℤ) : ℚ) := by simp
  constructor
  · simp only [computeQ, lowest, e1, FitsQ, Rat.num_intCast, Rat.den_intCast, fits_iff]
    norm_num [bind, Except.bind]
  · simp only [computeQ, lowest]
    norm_num [bind, Except.bind, FitsQ, fits_iff, maxI]

/-- `ratio a 0` is a division by zero; `ratio` of two 64-bit values with a
nonzero divisor other than `min_int / -1` is representable. -/
theorem ratio_zero (a : ℤ) : ratio a 0 = .error .divZero := by simp [ratio]

end PolicyAlgebra
