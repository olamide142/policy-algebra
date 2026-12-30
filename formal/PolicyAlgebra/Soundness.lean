import PolicyAlgebra.SoundnessLemmas

/-!
# M3 · Soundness of the range analysis (S1, S2, V1)

Specification: `docs/analysis.md` §4–§6.

* **S1** (`soundI`, `soundB`, `soundQ`): for every valuation in `γ(E)`, a
  successful evaluation's value lies in the abstract value, and a failed
  evaluation's kind is flagged (not `Impossible`) among the checks.
* **S2** (`assumeSound`): `assume E b t` keeps every valuation in `γ(E)`
  under which `b` evaluates to `t`.
* **V1** (`v1_safe`): if no check is flagged, evaluation does not fail for
  any valuation admitted by the contracts.

Hypotheses: literals are 64-bit (`WF*`), and the random draw meets its
contract (`DrawOK`). A3 (deterministic getters) is built into the model: a
valuation is a function.
-/

-- Theorems carry the section's decidability instances whether or not a
-- proof uses them; that is intended.
set_option linter.unusedSectionVars false

namespace PolicyAlgebra

open Ival

def ResI (r : Except Err ℤ) (o : Out Ival) : Prop :=
  match r with
  | .ok v => Fits v ∧ mem v o.v
  | .error e => Flagged e.kind o.checks

def ResB (r : Except Err Bool) (o : Out BAbs) : Prop :=
  match r with
  | .ok b => BAbs.Mem b o.v
  | .error e => Flagged e.kind o.checks

def ResQ (r : Except Err ℚ) (o : Out QAbs) : Prop :=
  match r with
  | .ok q => FitsQ q ∧ QAbs.Mem q o.v
  | .error e => Flagged e.kind o.checks

theorem flagged_ite {k : Kind} {l : List Check} (h : Flagged k l) :
    Flagged k (if l = [] then [] else l) := by
  split_ifs with hl
  · subst hl; obtain ⟨c, hc, -⟩ := h; exact absurd hc (List.not_mem_nil)
  · exact h

/-! ## Integer operators -/

theorem arith_ok {op : Arith} {x y v : ℤ} {a b : Ival} (hx : Fits x) (hy : Fits y)
    (ha : mem x a) (hb : mem y b) (h : compute op x y = .ok v) :
    Fits v ∧ mem v (clip (arithAbs op a b).1) := by
  have hv := compute_fits hx hy h
  refine ⟨hv, mem_clip ?_ hv⟩
  cases op <;> simp only [compute, arithAbs] at h ⊢
  · rw [fit_ok] at h; rw [h.2]; exact mem_add ha hb
  · rw [fit_ok] at h; rw [h.2]; exact mem_sub ha hb
  · cases h; exact mem_min ha hb
  · cases h; exact mem_max ha hb
  · rw [fit_ok] at h; rw [h.2]; exact mem_mul ha hb
  · split_ifs at h with hy0
    rw [fit_ok] at h; rw [h.2]; exact mem_div _ ha hb hy0 hy
  · split_ifs at h with hy0
    rw [fit_ok] at h; rw [h.2]; exact mem_div _ ha hb hy0 hy

theorem arith_err {op : Arith} {x y : ℤ} {a b : Ival} {e : AErr} (hy : Fits y)
    (ha : mem x a) (hb : mem y b) (h : compute op x y = .error e) :
    Flagged e.kind (arithAbs op a b).2 := by
  cases op <;> simp only [compute, arithAbs] at h ⊢
  · rw [fit_error] at h; obtain ⟨hnf, rfl⟩ := h
    exact ⟨_, List.mem_singleton_self _, rfl, overflowCheck_ne (mem_add ha hb) hnf⟩
  · rw [fit_error] at h; obtain ⟨hnf, rfl⟩ := h
    exact ⟨_, List.mem_singleton_self _, rfl, overflowCheck_ne (mem_sub ha hb) hnf⟩
  · cases h
  · cases h
  · rw [fit_error] at h; obtain ⟨hnf, rfl⟩ := h
    exact ⟨_, List.mem_singleton_self _, rfl, overflowCheck_ne (mem_mul ha hb) hnf⟩
  · split_ifs at h with hy0
    · cases h; subst hy0
      exact ⟨_, List.mem_cons_self .., rfl, zeroCheck_ne hb⟩
    · rw [fit_error] at h; obtain ⟨hnf, rfl⟩ := h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, overflowCheck_ne (mem_div _ ha hb hy0 hy) hnf⟩
  · split_ifs at h with hy0
    · cases h; subst hy0
      exact ⟨_, List.mem_cons_self .., rfl, zeroCheck_ne hb⟩
    · rw [fit_error] at h; obtain ⟨hnf, rfl⟩ := h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, overflowCheck_ne (mem_div _ ha hb hy0 hy) hnf⟩

theorem mulDiv_ok {r : Rounding} {x y z v : ℤ} {a b c : Ival} (ha : mem x a) (hb : mem y b)
    (hc : mem z c) (hz : Fits z) (h : mulDiv r x y z = .ok v) :
    Fits v ∧ mem v (clip (div r (mul a b) c)) := by
  unfold mulDiv at h
  split_ifs at h with hz0
  rw [fit_ok] at h
  rw [h.2]
  exact ⟨h.1, mem_clip (mem_div r (mem_mul ha hb) hc hz0 hz) h.1⟩

theorem mulDiv_err {r : Rounding} {x y z : ℤ} {a b c : Ival} {e : AErr} (ha : mem x a)
    (hb : mem y b) (hc : mem z c) (hz : Fits z) (h : mulDiv r x y z = .error e) :
    Flagged e.kind [⟨.divZero, zeroCheck c⟩, ⟨.overflow, overflowCheck (div r (mul a b) c)⟩] := by
  unfold mulDiv at h
  split_ifs at h with hz0
  · cases h; subst hz0; exact ⟨_, List.mem_cons_self .., rfl, zeroCheck_ne hc⟩
  · rw [fit_error] at h; obtain ⟨hnf, rfl⟩ := h
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, overflowCheck_ne (mem_div r (mem_mul ha hb) hc hz0 hz) hnf⟩

/-! ## Rational operators -/

theorem add_eq_div' (x y : ℚ) :
    x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / (((x.den : ℤ) * y.den : ℤ) : ℚ) := by
  rw [add_eq_div]; push_cast; ring

theorem sub_eq_div' (x y : ℚ) :
    x - y = ((x.num * y.den - y.num * x.den : ℤ) : ℚ) / (((x.den : ℤ) * y.den : ℤ) : ℚ) := by
  rw [sub_eq_div]; push_cast; ring

theorem mul_eq_div' (x y : ℚ) :
    x * y = ((x.num * y.num : ℤ) : ℚ) / (((x.den : ℤ) * y.den : ℤ) : ℚ) := by
  rw [mul_eq_div]; push_cast; ring

/-- The common shape of `+`, `−`, `×`: the result is `N / D` with `N ∈ n`,
`D ∈ d`, `D > 0`, and its value lies in `vint`. -/
theorem ratOp_common {v : ℚ} {N D : ℤ} {n d vint : Ival} (hv : v = (N : ℚ) / D) (hN : mem N n)
    (hD : mem D d) (hDp : 0 < D) (hval : memQ v vint) (hf : FitsQ v) :
    FitsQ v ∧ QAbs.Mem v ⟨meet (clip vint) (aroundZero (reducedNum n)), reducedNum n, reducedDen d⟩ := by
  subst hv
  refine ⟨hf, ?_, mem_reducedNum hN hDp hf, mem_reducedDen hD hDp.ne' hf⟩
  exact memQ_meet (memQ_clip hval hf) (memQ_aroundZero_of_num (mem_reducedNum hN hDp hf))

theorem den_pos_prod (x y : ℚ) : 0 < (x.den : ℤ) * y.den := by
  have := x.den_pos; have := y.den_pos; positivity

theorem ratOp_sound (op : RatOp) {x y : ℚ} {qa qb : QAbs} (hx : FitsQ x) (hy : FitsQ y)
    (ha : QAbs.Mem x qa) (hb : QAbs.Mem y qb) :
    (∀ v, computeQ op x y = .ok v → FitsQ v ∧ QAbs.Mem v (ratOp op qa qb).1) ∧
    (∀ e, computeQ op x y = .error e → Flagged e.kind (ratOp op qa qb).2.1) := by
  have hnb : ¬ (qa.value = bot ∨ qb.value = bot) := by
    rintro (h | h)
    · have := ha.1; rw [h] at this; exact this
    · have := hb.1; rw [h] at this; exact this
  obtain ⟨hav, han, had⟩ := ha
  obtain ⟨hbv, hbn, hbd⟩ := hb
  have hxd : mem (x.den : ℤ) qa.den := had
  unfold ratOp
  simp only [hnb, ↓reduceIte]
  cases op
  · -- add
    have hN := mem_add (mem_mul han hbd) (mem_mul hbn had)
    have hD := mem_mul had hbd
    have hDp := den_pos_prod x y
    constructor
    · intro v h
      simp only [computeQ, lowest_ok] at h
      obtain ⟨hf, rfl⟩ := h
      exact ratOp_common (add_eq_div' x y) hN hD hDp (memQ_add hav hbv) hf
    · intro e h
      simp only [computeQ, lowest] at h
      split_ifs at h with hf
      cases h
      rw [add_eq_div' x y] at hf
      exact ⟨_, List.mem_singleton_self _, rfl, rationalCheck_ne hN hD hDp.ne' hf⟩
  · -- sub
    have hN := mem_sub (mem_mul han hbd) (mem_mul hbn had)
    have hD := mem_mul had hbd
    have hDp := den_pos_prod x y
    constructor
    · intro v h
      simp only [computeQ, lowest_ok] at h
      obtain ⟨hf, rfl⟩ := h
      exact ratOp_common (sub_eq_div' x y) hN hD hDp (memQ_sub hav hbv) hf
    · intro e h
      simp only [computeQ, lowest] at h
      split_ifs at h with hf
      cases h
      rw [sub_eq_div' x y] at hf
      exact ⟨_, List.mem_singleton_self _, rfl, rationalCheck_ne hN hD hDp.ne' hf⟩
  · -- mul
    have hN := mem_mul han hbn
    have hD := mem_mul had hbd
    have hDp := den_pos_prod x y
    constructor
    · intro v h
      simp only [computeQ, lowest_ok] at h
      obtain ⟨hf, rfl⟩ := h
      exact ratOp_common (mul_eq_div' x y) hN hD hDp (memQ_mul hav hbv) hf
    · intro e h
      simp only [computeQ, lowest] at h
      split_ifs at h with hf
      cases h
      rw [mul_eq_div' x y] at hf
      exact ⟨_, List.mem_singleton_self _, rfl, rationalCheck_ne hN hD hDp.ne' hf⟩
  · -- div
    by_cases hz : isPointZero qb.num
    · simp only [hz, ↓reduceIte]
      have hy0 : y = 0 := Rat.num_eq_zero.mp (eq_zero_of_isPointZero hbn hz)
      constructor
      · intro v h; simp [computeQ, hy0] at h
      · intro e h
        simp only [computeQ, hy0, ↓reduceIte] at h
        cases h
        have h0 : y.num = 0 := by rw [hy0]; rfl
        exact ⟨_, List.mem_singleton_self _, rfl, zeroCheck_ne (by rw [← h0]; exact hbn)⟩
    · simp only [hz, ↓reduceIte]
      by_cases hy0 : y = 0
      · constructor
        · intro v h; simp [computeQ, hy0] at h
        · intro e h
          simp only [computeQ, hy0, ↓reduceIte] at h
          cases h
          have : y.num = 0 := by rw [hy0]; rfl
          exact ⟨_, List.mem_cons_self .., rfl, zeroCheck_ne (by rw [← this]; exact hbn)⟩
      · have hyn : y.num ≠ 0 := Rat.num_ne_zero.mpr hy0
        have hN := mem_mul han hbd
        have hD := mem_mul had hbn
        have hD0 : (x.den : ℤ) * y.num ≠ 0 := mul_ne_zero (by exact_mod_cast x.den_ne_zero) hyn
        have hxy := div_eq_div x y hy0
        constructor
        · intro v h
          simp only [computeQ, hy0, ↓reduceIte, lowest_ok] at h
          obtain ⟨hf, rfl⟩ := h
          refine ⟨hf, ?_, ?_, ?_⟩
          · apply memQ_meet
            · split_ifs with hcz
              · exact fitsQ_bounds hf
              · -- the divisor's hull excludes 0, so |y| ≥ 1
                obtain ⟨a1, a2, hqa⟩ : ∃ a1 a2, qa.value = I a1 a2 := by
                  cases h' : qa.value with
                  | bot => rw [h'] at hav; exact hav.elim
                  | I a1 a2 => exact ⟨a1, a2, rfl⟩
                have hy1 : (1 : ℚ) ≤ |y| := by
                  cases h' : qb.value with
                  | bot => rw [h'] at hbv; exact hbv.elim
                  | I c d =>
                    rw [h'] at hbv hcz
                    simp only [containsZero, mem, not_and_or, not_le] at hcz
                    obtain ⟨hb1, hb2⟩ := hbv
                    rcases hcz with hc | hc
                    · have : (1 : ℚ) ≤ y := le_trans (by exact_mod_cast hc) hb1
                      rw [abs_of_pos (by linarith)]; exact this
                    · have : y ≤ -1 := le_trans hb2 (by exact_mod_cast (show d ≤ -1 by omega))
                      rw [abs_of_neg (by linarith)]; linarith
                have hyf := abs_le_far_of_fitsQ hy
                rw [hqa] at hav ⊢
                have hfl := mem_divQ .floor hav.1 hav.2 hbv hy1 hyf
                have hce := mem_divQ .ceil hav.1 hav.2 hbv hy1 hyf
                obtain ⟨lo, hlo, hlo'⟩ := mem_lower hfl
                obtain ⟨hi, hhi, hhi'⟩ := mem_upper hce
                rw [hlo, hhi]
                apply memQ_clip _ hf
                apply memQ_ofWide
                · have := Int.floor_le (x / y)
                  have : (lo : ℚ) ≤ ⌊x / y⌋ := by exact_mod_cast hlo'
                  simp only [roundQ] at *
                  linarith
                · have := Int.le_ceil (x / y)
                  have : (⌈x / y⌉ : ℚ) ≤ hi := by exact_mod_cast hhi'
                  simp only [roundQ] at *
                  linarith
            · rw [hxy]
              exact memQ_aroundZero_of_num (mem_symmetric hN hD0 (hxy ▸ hf))
          · rw [hxy]; exact mem_symmetric hN hD0 (hxy ▸ hf)
          · rw [hxy]; exact mem_reducedDen hD hD0 (hxy ▸ hf)
        · intro e h
          simp only [computeQ, hy0, ↓reduceIte, lowest] at h
          split_ifs at h with hf
          cases h
          rw [hxy] at hf
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, rationalCheck_ne hN hD hD0 hf⟩
  · -- min
    constructor
    · intro v h
      simp only [computeQ] at h; cases h
      refine ⟨fitsQ_min hx hy, memQ_min hav hbv, ?_, ?_⟩
      · rcases le_total x y with h | h
        · rw [min_eq_left h]; exact mem_join_left _ han
        · rw [min_eq_right h]; exact mem_join_right _ hbn
      · rcases le_total x y with h | h
        · rw [min_eq_left h]; exact mem_join_left _ had
        · rw [min_eq_right h]; exact mem_join_right _ hbd
    · intro e h; simp [computeQ] at h
  · -- max
    constructor
    · intro v h
      simp only [computeQ] at h; cases h
      refine ⟨fitsQ_max hx hy, memQ_max hav hbv, ?_, ?_⟩
      · rcases le_total x y with h | h
        · rw [max_eq_right h]; exact mem_join_right _ hbn
        · rw [max_eq_left h]; exact mem_join_left _ han
      · rcases le_total x y with h | h
        · rw [max_eq_right h]; exact mem_join_right _ hbd
        · rw [max_eq_left h]; exact mem_join_left _ had
    · intro e h; simp [computeQ] at h

/-! ## Features that were read are present -/

variable (ρ : Valuation)

mutual
theorem depsI_ok : ∀ (e : IExpr) {v : ℤ}, evalI ρ e = .ok v → ∀ f ∈ depsI e, ρ.int f ≠ none
  | .lit _, _, _, f, hf => by simp [depsI] at hf
  | .feat g, v, h, f, hf => by
      simp only [depsI, List.mem_singleton] at hf
      subst hf
      simp only [evalI] at h
      intro hn; rw [hn] at h; cases h
  | .arith _ a b, v, h, f, hf => by
      simp only [evalI] at h
      cases ha : evalI ρ a with
      | error e => rw [ha] at h; cases h
      | ok x =>
        rw [ha] at h
        cases hb : evalI ρ b with
        | error e => rw [hb] at h; cases h
        | ok y =>
          simp only [depsI, List.mem_append] at hf
          rcases hf with hf | hf
          · exact depsI_ok a ha f hf
          · exact depsI_ok b hb f hf
  | .uniform _ s b, v, h, f, hf => by
      simp only [evalI] at h
      cases hs : evalI ρ s with
      | error e => rw [hs] at h; cases h
      | ok x =>
        rw [hs] at h
        cases hb : evalI ρ b with
        | error e => rw [hb] at h; cases h
        | ok y =>
          simp only [depsI, List.mem_append] at hf
          rcases hf with hf | hf
          · exact depsI_ok s hs f hf
          · exact depsI_ok b hb f hf
  | .round _ q, v, h, f, hf => by
      simp only [evalI] at h
      cases hq : evalQ ρ q with
      | error e => rw [hq] at h; cases h
      | ok x => exact depsQ_ok q hq f hf
  | .mulDiv _ a b c, v, h, f, hf => by
      simp only [evalI] at h
      cases ha : evalI ρ a with
      | error e => rw [ha] at h; cases h
      | ok x =>
        rw [ha] at h
        cases hb : evalI ρ b with
        | error e => rw [hb] at h; cases h
        | ok y =>
          rw [hb] at h
          cases hc : evalI ρ c with
          | error e => rw [hc] at h; cases h
          | ok z =>
            simp only [depsI, List.mem_append] at hf
            rcases hf with (hf | hf) | hf
            · exact depsI_ok a ha f hf
            · exact depsI_ok b hb f hf
            · exact depsI_ok c hc f hf

theorem depsQ_ok : ∀ (e : QExpr) {v : ℚ}, evalQ ρ e = .ok v → ∀ f ∈ depsQ e, ρ.int f ≠ none
  | .ofInt a, v, h, f, hf => by
      simp only [evalQ] at h
      cases ha : evalI ρ a with
      | error e => rw [ha] at h; cases h
      | ok x => exact depsI_ok a ha f hf
  | .arith _ a b, v, h, f, hf => by
      simp only [evalQ] at h
      cases ha : evalQ ρ a with
      | error e => rw [ha] at h; cases h
      | ok x =>
        rw [ha] at h
        cases hb : evalQ ρ b with
        | error e => rw [hb] at h; cases h
        | ok y =>
          simp only [depsQ, List.mem_append] at hf
          rcases hf with hf | hf
          · exact depsQ_ok a ha f hf
          · exact depsQ_ok b hb f hf
end

/-! ## The main theorems -/

variable {ρ} (hd : ρ.DrawOK)

include hd in
mutual
/-- **S1** for integer expressions. -/
theorem soundI : ∀ (e : IExpr) (E : AEnv), WFI e → InEnv ρ E → ResI (evalI ρ e) (absI E e)
  | .lit n, E, hwf, hE => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalI, absI, ResI, reduceCtorEq, ↓reduceIte]
      exact ⟨hwf, mem_point n⟩
  | .feat f, E, _, hE => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      have hf := hE (f, .int)
      simp only [FactOK, FactOKI] at hf
      simp only [evalI, absI, lookup_some, mask_some]
      cases hv : ρ.int f with
      | none =>
        rw [hv] at hf
        simp only [ResI, Err.kind]
        exact ⟨_, List.mem_singleton_self _, rfl, by simp [hf]⟩
      | some v =>
        rw [hv] at hf
        exact ⟨hf.1, mem_clip hf.2 hf.1⟩
  | .arith op l r, E, hwf, hE => by
      have ihl := soundI l E hwf.1 hE
      have ihr := soundI r E hwf.2 hE
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalI, absI, mask_some]
      cases hl : evalI ρ l with
      | error e =>
        rw [hl] at ihl
        exact flagged_append_left _ (flagged_append_left _ ihl)
      | ok x =>
        rw [hl] at ihl
        cases hr : evalI ρ r with
        | error e =>
          rw [hr] at ihr
          exact flagged_append_left _ (flagged_append_right _ ihr)
        | ok y =>
          rw [hr] at ihr
          cases hc : compute op x y with
          | ok v => simp only [hc, ResI]; exact arith_ok ihl.1 ihr.1 ihl.2 ihr.2 hc
          | error a =>
            have hk := arith_err ihr.1 ihl.2 ihr.2 hc
            cases a <;> simp only [hc, ResI, Err.kind] <;>
              exact flagged_append_right _ (flagged_ite hk)
  | .uniform st s b, E, hwf, hE => by
      have ihs := soundI s E hwf.1 hE
      have ihb := soundI b E hwf.2 hE
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalI, absI, mask_some, nodeW_some]
      cases hs : evalI ρ s with
      | error e =>
        rw [hs] at ihs
        exact flagged_append_left _ (flagged_append_left _ ihs)
      | ok sv =>
        cases hb : evalI ρ b with
        | error e =>
          rw [hb] at ihb
          exact flagged_append_left _ (flagged_append_right _ ihb)
        | ok bv =>
          rw [hb] at ihb
          by_cases hneg : bv ≤ 0
          · simp only [hneg, ↓reduceIte, ResI, Err.kind]
            exact flagged_append_right _ ⟨_, List.mem_singleton_self _, rfl,
              nonnegCheck_ne (mem_sub ihb.2 (mem_point 1)) (by omega)⟩
          · simp only [hneg, ↓reduceIte, ResI]
            have hpos : 0 < bv := by omega
            obtain ⟨d0, d1⟩ := hd sv st bv hpos
            have hm : mem bv (meet (absI (some F) b).v (atLeast 1)) :=
              mem_meet ihb.2 (mem_ofWide (by omega) (far_bounds ihb.1).2)
            obtain ⟨hi, hhi, hle⟩ := mem_upper hm
            rw [hhi]
            refine ⟨?_, mem_ofWide d0 (by omega)⟩
            have := ihb.1; rw [fits_iff] at this ⊢; constructor <;> omega
  | .round r q, E, hwf, hE => by
      have ih := soundQ q E hwf hE
      simp only [evalI, absI]
      cases hq : evalQ ρ q with
      | error e => rw [hq] at ih; exact ih
      | ok x =>
        rw [hq] at ih
        obtain ⟨hf, hm, -, -⟩ := ih
        refine ⟨q4_fits r hf, ?_⟩
        cases hv : (absQ E q).v.value with
        | bot => rw [hv] at hm; exact hm.elim
        | I lo hi =>
          rw [hv] at hm
          exact roundQ_between r hm.1 hm.2
  | .mulDiv r a b c, E, hwf, hE => by
      have iha := soundI a E hwf.1 hE
      have ihb := soundI b E hwf.2.1 hE
      have ihc := soundI c E hwf.2.2 hE
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalI, absI, mask_some, nodeW_some]
      cases ha : evalI ρ a with
      | error e =>
        rw [ha] at iha
        exact flagged_append_left _ (flagged_append_left _ (flagged_append_left _ iha))
      | ok x =>
        rw [ha] at iha
        cases hb : evalI ρ b with
        | error e =>
          rw [hb] at ihb
          exact flagged_append_left _ (flagged_append_left _ (flagged_append_right _ ihb))
        | ok y =>
          rw [hb] at ihb
          cases hc : evalI ρ c with
          | error e =>
            rw [hc] at ihc
            exact flagged_append_left _ (flagged_append_right _ ihc)
          | ok z =>
            rw [hc] at ihc
            cases hm : mulDiv r x y z with
            | ok v => simp only [hm, ResI]; exact mulDiv_ok iha.2 ihb.2 ihc.2 ihc.1 hm
            | error e =>
              have hk := mulDiv_err iha.2 ihb.2 ihc.2 ihc.1 hm
              cases e <;> simp only [hm, ResI, Err.kind] <;> exact flagged_append_right _ hk

/-- **S1** for Boolean expressions. -/
theorem soundB : ∀ (e : BExpr) (E : AEnv), WFB e → InEnv ρ E → ResB (evalB ρ e) (absB E e)
  | .lit b, E, _, hE => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      cases b <;> simp [evalB, absB, ResB, BAbs.Mem]
  | .feat f, E, _, hE => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      have hf := hE (f, .bool)
      simp only [FactOK, FactOKB] at hf
      simp only [evalB, absB, lookup_some, mask_some]
      cases hv : ρ.bool f with
      | none =>
        rw [hv] at hf
        simp only [ResB, Err.kind]
        exact ⟨_, List.mem_singleton_self _, rfl, by simp [hf]⟩
      | some b =>
        rw [hv] at hf
        cases b <;> simp_all [ResB, BAbs.Mem]
  | .cmp op l r, E, hwf, hE => by
      have ihl := soundI l E hwf.1 hE
      have ihr := soundI r E hwf.2 hE
      simp only [evalB, absB]
      cases hl : evalI ρ l with
      | error e => rw [hl] at ihl; exact flagged_append_left _ ihl
      | ok x =>
        rw [hl] at ihl
        cases hr : evalI ρ r with
        | error e => rw [hr] at ihr; exact flagged_append_right _ ihr
        | ok y =>
          rw [hr] at ihr
          exact cmpAbs_sound op ihl.2 ihr.2
  | .and l r, E, hwf, hE => by
      have ihl := soundB l E hwf.1 hE
      simp only [evalB, absB]
      cases hl : evalB ρ l with
      | error e => rw [hl] at ihl; exact flagged_append_left _ ihl
      | ok bl =>
        rw [hl] at ihl
        cases bl
        · simp only [ResB, BAbs.Mem] at ihl ⊢; simp at ihl; simp [ihl]
        · have hE' := assumeSound l E true hwf.1 hE hl
          have ihr := soundB r _ hwf.2 hE'
          cases hr : evalB ρ r with
          | error e => rw [hr] at ihr; exact flagged_append_right _ ihr
          | ok br =>
            rw [hr] at ihr
            simp only [ResB, BAbs.Mem] at ihl ihr ⊢
            cases br <;> simp_all
  | .or l r, E, hwf, hE => by
      have ihl := soundB l E hwf.1 hE
      simp only [evalB, absB]
      cases hl : evalB ρ l with
      | error e => rw [hl] at ihl; exact flagged_append_left _ ihl
      | ok bl =>
        rw [hl] at ihl
        cases bl
        · have hE' := assumeSound l E false hwf.1 hE hl
          have ihr := soundB r _ hwf.2 hE'
          cases hr : evalB ρ r with
          | error e => rw [hr] at ihr; exact flagged_append_right _ ihr
          | ok br =>
            rw [hr] at ihr
            simp only [ResB, BAbs.Mem] at ihl ihr ⊢
            cases br <;> simp_all
        · simp only [ResB, BAbs.Mem] at ihl ⊢; simp at ihl; simp [ihl]
  | .not l, E, hwf, hE => by
      have ihl := soundB l E hwf hE
      simp only [evalB, absB]
      cases hl : evalB ρ l with
      | error e => rw [hl] at ihl; exact ihl
      | ok b => rw [hl] at ihl; cases b <;> simp_all [ResB, BAbs.Mem]
  | .ratCmp op l r, E, hwf, hE => by
      have ihl := soundQ l E hwf.1 hE
      have ihr := soundQ r E hwf.2 hE
      simp only [evalB, absB]
      cases hl : evalQ ρ l with
      | error e => rw [hl] at ihl; exact flagged_append_left _ ihl
      | ok x =>
        rw [hl] at ihl
        cases hr : evalQ ρ r with
        | error e => rw [hr] at ihr; exact flagged_append_right _ ihr
        | ok y =>
          rw [hr] at ihr
          exact cmpAbs_soundQ op ihl.2.1 ihr.2.1

/-- **S1** for rational expressions. -/
theorem soundQ : ∀ (e : QExpr) (E : AEnv), WFQ e → InEnv ρ E → ResQ (evalQ ρ e) (absQ E e)
  | .ofInt a, E, hwf, hE => by
      have ih := soundI a E hwf hE
      simp only [evalQ, absQ]
      cases ha : evalI ρ a with
      | error e => rw [ha] at ih; exact ih
      | ok x =>
        rw [ha] at ih
        refine ⟨fitsQ_intCast ih.1, memQ_intCast.mpr ih.2, by simp only [qOfInt, Rat.num_intCast]; exact ih.2, ?_⟩
        simp only [qOfInt, ne_bot_of_mem ih.2, ↓reduceIte, Rat.den_intCast, Nat.cast_one]
        exact mem_point 1
  | .arith op l r, E, hwf, hE => by
      have ihl := soundQ l E hwf.1 hE
      have ihr := soundQ r E hwf.2 hE
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalQ, absQ, mask_some]
      cases hl : evalQ ρ l with
      | error e =>
        rw [hl] at ihl
        exact flagged_append_left _ (flagged_append_left _ ihl)
      | ok x =>
        rw [hl] at ihl
        cases hr : evalQ ρ r with
        | error e =>
          rw [hr] at ihr
          exact flagged_append_left _ (flagged_append_right _ ihr)
        | ok y =>
          rw [hr] at ihr
          obtain ⟨hok, herr⟩ := ratOp_sound op ihl.1 ihr.1 ihl.2 ihr.2
          cases hc : computeQ op x y with
          | ok v => simp only [hc, ResQ]; exact hok v hc
          | error a =>
            have hk := herr a hc
            cases a <;> simp only [hc, ResQ, Err.kind] <;>
              exact flagged_append_right _ (flagged_ite hk)

/-- **S2.** Refinement keeps every valuation under which the condition has the
assumed outcome. -/
theorem assumeSound : ∀ (e : BExpr) (E : AEnv) (t : Bool), WFB e → InEnv ρ E →
    evalB ρ e = .ok t → InEnv ρ (assume E e t)
  | .lit b, E, t, _, hE, h => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalB] at h; cases h
      simpa [assume] using hE
  | .not x, E, t, hwf, hE, h => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalB] at h
      cases hx : evalB ρ x with
      | error e => rw [hx] at h; cases h
      | ok b =>
        rw [hx] at h; cases h
        simp only [assume, reduceCtorEq, ↓reduceIte, Bool.not_not]
        exact assumeSound x _ b hwf hE hx
  | .and x y, E, t, hwf, hE, h => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalB] at h
      simp only [assume, reduceCtorEq, ↓reduceIte]
      cases hx : evalB ρ x with
      | error e => rw [hx] at h; cases h
      | ok bx =>
        rw [hx] at h
        cases bx
        · cases h
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact inEnv_join (Or.inl (assumeSound x _ false hwf.1 hE hx))
        · have h1 := assumeSound x _ true hwf.1 hE hx
          cases t
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact inEnv_join (Or.inr (assumeSound y _ false hwf.2 h1 h))
          · simp only [↓reduceIte]
            exact assumeSound y _ true hwf.2 h1 h
  | .or x y, E, t, hwf, hE, h => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalB] at h
      simp only [assume, reduceCtorEq, ↓reduceIte]
      cases hx : evalB ρ x with
      | error e => rw [hx] at h; cases h
      | ok bx =>
        rw [hx] at h
        cases bx
        · have h1 := assumeSound x _ false hwf.1 hE hx
          cases t
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact assumeSound y _ false hwf.2 h1 h
          · simp only [↓reduceIte]
            exact inEnv_join (Or.inr (assumeSound y _ true hwf.2 h1 h))
        · cases h
          simp only [↓reduceIte]
          exact inEnv_join (Or.inl (assumeSound x _ true hwf.1 hE hx))
  | .feat f, E, t, _, hE, h => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalB] at h
      cases hv : ρ.bool f with
      | none => rw [hv] at h; cases h
      | some b =>
        rw [hv] at h; cases h
        have hf := hE (f, .bool)
        simp only [FactOK, FactOKB, hv] at hf
        simp only [assume, reduceCtorEq, ↓reduceIte, lookup_some]
        apply inEnv_update hE
        · simp only [FactOK, FactOKB, hv]
          exact mem_meet hf (mem_point _)
        · intro _; rfl
  | .cmp op l r, E, t, hwf, hE, h => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalB] at h
      cases hl : evalI ρ l with
      | error e => rw [hl] at h; cases h
      | ok x =>
        rw [hl] at h
        cases hr : evalI ρ r with
        | error e => rw [hr] at h; cases h
        | ok y =>
          rw [hr] at h
          cases h
          have hE1 : InEnv ρ (present (some F) (depsI l ++ depsI r)) := by
            apply inEnv_present _ hE
            intro f hf
            rcases List.mem_append.mp hf with hf | hf
            · exact depsI_ok ρ l hl f hf
            · exact depsI_ok ρ r hr f hf
          have sx := soundI l _ hwf.1 hE1
          have sy := soundI r _ hwf.2 hE1
          rw [hl] at sx; rw [hr] at sy
          have hb := cmpAbs_sound op sx.2 sy.2
          simp only [assume, reduceCtorEq, ↓reduceIte]
          generalize present (some F) (depsI l ++ depsI r) = E1 at hE1 sx sy hb ⊢
          have hcond : ((op.eval x y && !(cmpAbs op (absI E1 l).v (absI E1 r).v).t) ||
              (!op.eval x y && !(cmpAbs op (absI E1 l).v (absI E1 r).v).f)) = false := by
            cases hop : op.eval x y <;> simp_all [BAbs.Mem]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          -- Refine both leaves by the outcome that held.
          have refine : ∀ op' : Cmp, op'.eval x y = true →
              InEnv ρ (refineLeaf (refineLeaf E1 l (boundFor op' (absI E1 r).v)) r
                (boundFor (flip op') (absI E1 l).v)) := by
            intro op' hop'
            apply inEnv_refineLeaf
            · apply inEnv_refineLeaf hE1
              intro f hf; subst hf
              simp only [evalI] at hl
              cases hv : ρ.int f with
              | none => rw [hv] at hl; cases hl
              | some v =>
                rw [hv] at hl; cases hl
                exact ⟨_, rfl, boundFor_sound sx.1 sy.2 hop'⟩
            · intro f hf; subst hf
              simp only [evalI] at hr
              cases hv : ρ.int f with
              | none => rw [hv] at hr; cases hr
              | some v =>
                rw [hv] at hr; cases hr
                exact ⟨_, rfl, boundFor_sound sy.1 sx.2 (by rw [flip_sound]; exact hop')⟩
          cases ht : op.eval x y
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hn : negate op with
            | none => exact hE1
            | some op' => exact refine op' (negate_sound hn ht)
          · simp only [↓reduceIte]
            exact refine op ht
  | .ratCmp op l r, E, t, hwf, hE, h => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [evalB] at h
      cases hl : evalQ ρ l with
      | error e => rw [hl] at h; cases h
      | ok x =>
        rw [hl] at h
        cases hr : evalQ ρ r with
        | error e => rw [hr] at h; cases h
        | ok y =>
          rw [hr] at h
          cases h
          have hE1 : InEnv ρ (present (some F) (depsQ l ++ depsQ r)) := by
            apply inEnv_present _ hE
            intro f hf
            rcases List.mem_append.mp hf with hf | hf
            · exact depsQ_ok ρ l hl f hf
            · exact depsQ_ok ρ r hr f hf
          have sx := soundQ l _ hwf.1 hE1
          have sy := soundQ r _ hwf.2 hE1
          rw [hl] at sx; rw [hr] at sy
          have hb := cmpAbs_soundQ op sx.2.1 sy.2.1
          simp only [assume, reduceCtorEq, ↓reduceIte]
          generalize present (some F) (depsQ l ++ depsQ r) = E1 at hE1 sx sy hb ⊢
          have hcond : ((op.eval x y && !(cmpAbs op (absQ E1 l).v.value (absQ E1 r).v.value).t) ||
              (!op.eval x y && !(cmpAbs op (absQ E1 l).v.value (absQ E1 r).v.value).f)) = false := by
            cases hop : op.eval x y <;> simp_all [BAbs.Mem]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact hE1
end

/-! ## Verdicts -/

include hd in
/-- **V1 (proven safe).** If an expression's analysis flags no check under
the contracts, it evaluates without failure for every valuation the
contracts accept. -/
theorem v1_safe (contracts : Key → Option Contract) (e : IExpr) (hwf : WFI e)
    (hsafe : ∀ c ∈ (absI (topEnv contracts) e).checks, c.status = .impossible)
    (hadm : Admissible contracts ρ) : ∃ v, evalI ρ e = .ok v ∧ mem v (absI (topEnv contracts) e).v := by
  have h := soundI hd e _ hwf hadm
  cases he : evalI ρ e with
  | ok v => rw [he] at h; exact ⟨v, rfl, h.2⟩
  | error err =>
    rw [he] at h
    obtain ⟨c, hc, -, hne⟩ := h
    exact absurd (hsafe c hc) hne

include hd in
/-- **V1** for conditions. -/
theorem v1_safeB (contracts : Key → Option Contract) (e : BExpr) (hwf : WFB e)
    (hsafe : ∀ c ∈ (absB (topEnv contracts) e).checks, c.status = .impossible)
    (hadm : Admissible contracts ρ) : ∃ b, evalB ρ e = .ok b := by
  have h := soundB hd e _ hwf hadm
  cases he : evalB ρ e with
  | ok b => exact ⟨b, rfl⟩
  | error err =>
    rw [he] at h
    obtain ⟨c, hc, -, hne⟩ := h
    exact absurd (hsafe c hc) hne

include hd in
/-- **V1** for rational expressions. -/
theorem v1_safeQ (contracts : Key → Option Contract) (e : QExpr) (hwf : WFQ e)
    (hsafe : ∀ c ∈ (absQ (topEnv contracts) e).checks, c.status = .impossible)
    (hadm : Admissible contracts ρ) : ∃ q, evalQ ρ e = .ok q ∧ FitsQ q := by
  have h := soundQ hd e _ hwf hadm
  cases he : evalQ ρ e with
  | ok q => rw [he] at h; exact ⟨q, rfl, h.1⟩
  | error err =>
    rw [he] at h
    obtain ⟨c, hc, -, hne⟩ := h
    exact absurd (hsafe c hc) hne

end PolicyAlgebra
