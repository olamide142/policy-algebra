import PolicyAlgebra.Analysis

/-!
# M3 · Lemmas for the soundness of the range analysis

Checks, comparisons, refinement, environments and the rational transfer
functions (`docs/analysis.md` §3–§5, Q♯1–Q♯5).
-/

namespace PolicyAlgebra

open Ival

/-! ## Environments -/

theorem inEnv_some {ρ : Valuation} {E : AEnv} (h : InEnv ρ E) : ∃ F, E = some F := by
  cases E with
  | none => exact h.elim
  | some F => exact ⟨F, rfl⟩

theorem mask_some (F : Key → Fact) (cs : List Check) : mask (some F) cs = cs := rfl
theorem nodeW_some (F : Key → Fact) (w : Option ℕ) : nodeW (some F) w = w := rfl

theorem lookup_some (F : Key → Fact) (k : Key) : lookup (some F) k = F k := rfl

/-- Updating a feature with a fact the valuation satisfies keeps it in `γ`.
(An empty range with `missing` would make `update` unsound; callers never
produce one, hence the hypothesis.) -/
theorem inEnv_update {ρ : Valuation} {E : AEnv} {k : Key} {x : Fact} (hE : InEnv ρ E)
    (hx : FactOK ρ k x) (hb : x.range = bot → x.missing = false) : InEnv ρ (update E k x) := by
  obtain ⟨F, rfl⟩ := inEnv_some hE
  simp only [update]
  split_ifs with h
  · exfalso
    have hm := hb h
    obtain ⟨f, ty⟩ := k
    cases ty <;> simp only [FactOK, FactOKI, FactOKB] at hx
    · cases hv : ρ.int f with
      | none => rw [hv] at hx; simp [hm] at hx
      | some v => rw [hv] at hx; rw [h] at hx; exact hx.2
    · cases hv : ρ.bool f with
      | none => rw [hv] at hx; simp [hm] at hx
      | some v => rw [hv] at hx; rw [h] at hx; exact hx
  · intro k'
    by_cases hk : k' = k
    · subst hk; simpa using hx
    · simp only [Function.update_of_ne hk]; exact hE k'

theorem factOK_join_left {ρ : Valuation} {k : Key} {x : Fact} (y : Fact) (h : FactOK ρ k x) :
    FactOK ρ k (joinFact x y) := by
  obtain ⟨f, ty⟩ := k
  cases ty <;> simp only [FactOK, FactOKI, FactOKB, joinFact] at h ⊢
  · cases hv : ρ.int f <;> rw [hv] at h <;> simp_all
    exact mem_join_left _ h.2
  · cases hv : ρ.bool f <;> rw [hv] at h <;> simp_all
    exact mem_join_left _ h

theorem factOK_join_right {ρ : Valuation} {k : Key} (x : Fact) {y : Fact} (h : FactOK ρ k y) :
    FactOK ρ k (joinFact x y) := by
  obtain ⟨f, ty⟩ := k
  cases ty <;> simp only [FactOK, FactOKI, FactOKB, joinFact] at h ⊢
  · cases hv : ρ.int f <;> rw [hv] at h <;> simp_all
    exact mem_join_right _ h.2
  · cases hv : ρ.bool f <;> rw [hv] at h <;> simp_all
    exact mem_join_right _ h

/-- `join_env` contains both environments. -/
theorem inEnv_join {ρ : Valuation} {E₁ E₂ : AEnv} (h : InEnv ρ E₁ ∨ InEnv ρ E₂) :
    InEnv ρ (joinEnv E₁ E₂) := by
  rcases h with h | h
  · obtain ⟨F, rfl⟩ := inEnv_some h
    cases E₂ with
    | none => exact h
    | some G => intro k; exact factOK_join_left _ (h k)
  · obtain ⟨G, rfl⟩ := inEnv_some h
    cases E₁ with
    | none => exact h
    | some F => intro k; exact factOK_join_right _ (h k)

/-- `present`: features that were read are present. -/
theorem inEnv_present {ρ : Valuation} (fs : List String) :
    ∀ {E : AEnv}, InEnv ρ E → (∀ f ∈ fs, ρ.int f ≠ none) → InEnv ρ (present E fs) := by
  induction fs with
  | nil => intro E hE _; exact hE
  | cons f fs ih =>
    intro E hE hfs
    simp only [present, List.foldl_cons]
    apply ih _ (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    obtain ⟨F, rfl⟩ := inEnv_some hE
    simp only [lookup_some]
    by_cases hm : (F (f, .int)).missing = true
    · simp only [hm, ↓reduceIte]
      apply inEnv_update hE
      · have := hE (f, .int)
        simp only [FactOK, FactOKI] at this ⊢
        cases hv : ρ.int f with
        | none => exact absurd hv (hfs f (List.mem_cons_self ..))
        | some v => rw [hv] at this; exact this
      · intro _; rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact hE

/-! ## Checks -/

def AErr.kind : AErr → Kind
  | .overflow => .overflow
  | .divZero => .divZero

theorem liftA_error {α : Type} {r : Except AErr α} {e : Err} (h : liftA r = .error e) :
    ∃ a, r = .error a ∧ e.kind = a.kind := by
  cases r with
  | ok v => simp [liftA] at h
  | error a => cases a <;> simp [liftA] at h <;> subst h <;> exact ⟨_, rfl, rfl⟩

theorem liftA_ok {α : Type} {r : Except AErr α} {v : α} (h : liftA r = .ok v) : r = .ok v := by
  cases r with
  | ok w => simpa [liftA] using h
  | error a => cases a <;> simp [liftA] at h

theorem flagged_append_left {k : Kind} {a : List Check} (b : List Check) (h : Flagged k a) :
    Flagged k (a ++ b) := by
  obtain ⟨c, hc, h⟩ := h; exact ⟨c, List.mem_append_left _ hc, h⟩

theorem flagged_append_right {k : Kind} (a : List Check) {b : List Check} (h : Flagged k b) :
    Flagged k (a ++ b) := by
  obtain ⟨c, hc, h⟩ := h; exact ⟨c, List.mem_append_right _ hc, h⟩

theorem overflowCheck_ne {x : ℤ} {t : Ival} (h : mem x t) (hx : ¬ Fits x) :
    overflowCheck t ≠ .impossible := by
  unfold overflowCheck
  split_ifs with h1 h2
  · exact absurd (fits_of_within h h1) hx
  · simp
  · simp

theorem zeroCheck_ne {t : Ival} (h : mem 0 t) : zeroCheck t ≠ .impossible := by
  have hz : containsZero t := h
  unfold zeroCheck
  simp only [hz, not_true_eq_false, ↓reduceIte]
  split_ifs <;> simp

theorem nonnegCheck_ne {x : ℤ} {t : Ival} (h : mem x t) (hx : x < 0) :
    nonnegCheck t ≠ .impossible := by
  cases t with
  | bot => exact h.elim
  | I lo hi =>
    simp only [nonnegCheck, lower, upper]
    have : ¬ (0 ≤ lo) := by have := h.1; omega
    rw [ite_eq_right this]
    split_ifs <;> simp

theorem mem_upper {x : ℤ} {t : Ival} (h : mem x t) : ∃ hi, upper t = some hi ∧ x ≤ hi := by
  cases t with
  | bot => exact h.elim
  | I lo hi => exact ⟨hi, rfl, h.2⟩

theorem mem_lower {x : ℤ} {t : Ival} (h : mem x t) : ∃ lo, lower t = some lo ∧ lo ≤ x := by
  cases t with
  | bot => exact h.elim
  | I lo hi => exact ⟨lo, rfl, h.1⟩

theorem ne_bot_of_mem {x : ℤ} {t : Ival} (h : mem x t) : t ≠ bot := by
  rintro rfl; exact h

theorem ne_bot_of_memQ {q : ℚ} {t : Ival} (h : memQ q t) : t ≠ bot := by
  rintro rfl; exact h

/-! ## Comparisons -/

/-- `cmp_abs` is sound for values in integer intervals, over `ℚ`. -/
theorem cmpAbs_soundQ (op : Cmp) {x y : ℚ} {a b : Ival} (ha : memQ x a) (hb : memQ y b) :
    BAbs.Mem (op.eval x y) (cmpAbs op a b) := by
  cases a with
  | bot => exact ha.elim
  | I a1 a2 =>
  cases b with
  | bot => exact hb.elim
  | I b1 b2 =>
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  have cast_lt : ∀ p q : ℤ, (p : ℚ) < q → p < q := fun p q h => by exact_mod_cast h
  have cast_le : ∀ p q : ℤ, (p : ℚ) ≤ q → p ≤ q := fun p q h => by exact_mod_cast h
  cases op <;> simp only [Cmp.eval, cmpAbs, BAbs.Mem]
  · by_cases h : x < y <;> simp [h]
    · exact cast_lt _ _ (by linarith)
    · exact cast_le _ _ (by push Not at h; linarith)
  · by_cases h : x ≤ y <;> simp [h]
    · exact cast_le _ _ (by linarith)
    · exact cast_lt _ _ (by push Not at h; linarith)
  · by_cases h : x = y <;> simp [h]
    · subst h
      have hle : max a1 b1 ≤ min a2 b2 :=
        cast_le _ _ (by push_cast; exact (max_le h1 h3).trans (le_min h2 h4))
      simp [meet, ofWide, hle]
    · by_contra hc
      push Not at hc
      obtain ⟨⟨e1, e2⟩, e3⟩ := hc
      subst e1 e2 e3
      apply h
      have hx : x = a1 := le_antisymm h2 h1
      have hy : y = a1 := le_antisymm h4 h3
      rw [hx, hy]
  · by_cases h : x ≥ y <;> simp [h]
    · exact cast_le _ _ (by linarith)
    · exact cast_lt _ _ (by push Not at h; linarith)
  · by_cases h : x > y <;> simp [h]
    · exact cast_lt _ _ (by linarith)
    · exact cast_le _ _ (by push Not at h; linarith)

theorem cmpAbs_sound (op : Cmp) {x y : ℤ} {a b : Ival} (ha : mem x a) (hb : mem y b) :
    BAbs.Mem (op.eval x y) (cmpAbs op a b) := by
  rw [← Cmp.eval_cast]
  exact cmpAbs_soundQ op (memQ_intCast.mpr ha) (memQ_intCast.mpr hb)

theorem negate_sound {op op' : Cmp} (h : negate op = some op') {x y : ℤ}
    (hf : op.eval x y = false) : op'.eval x y = true := by
  cases op <;> simp [negate] at h <;> subst h <;> simp_all [Cmp.eval]

theorem flip_sound (op : Cmp) (x y : ℤ) : (flip op).eval y x = op.eval x y := by
  cases op <;> simp [flip, Cmp.eval, eq_comm]

/-- `bound_for` contains every 64-bit `x` with `x op y` for some `y` in `b`. -/
theorem boundFor_sound {op : Cmp} {x y : ℤ} {b : Ival} (hx : Fits x) (hy : mem y b)
    (h : op.eval x y = true) : mem x (boundFor op b) := by
  obtain ⟨f1, f2⟩ := far_bounds hx
  cases b with
  | bot => exact hy.elim
  | I c d =>
    obtain ⟨h1, h2⟩ := hy
    cases op <;> simp [Cmp.eval] at h <;> simp only [boundFor, atMost, atLeast]
    · exact mem_ofWide f1 (by omega)
    · exact mem_ofWide f1 (by omega)
    · subst h; exact ⟨h1, h2⟩
    · exact mem_ofWide (by omega) f2
    · exact mem_ofWide (by omega) f2

/-- `refine_leaf` keeps every valuation whose leaf value lies in the bound. -/
theorem inEnv_refineLeaf {ρ : Valuation} {E : AEnv} {e : IExpr} {bound : Ival}
    (hE : InEnv ρ E) (h : ∀ f, e = .feat f → ∃ v, ρ.int f = some v ∧ mem v bound) :
    InEnv ρ (refineLeaf E e bound) := by
  cases e with
  | feat f =>
    obtain ⟨v, hv, hb⟩ := h f rfl
    obtain ⟨F, rfl⟩ := inEnv_some hE
    simp only [refineLeaf, lookup_some]
    by_cases heq : (F (f, .int)).range.meet bound = (F (f, .int)).range
    · simp only [heq, ↓reduceIte]; exact hE
    · simp only [heq, ↓reduceIte]
      have hf := hE (f, .int)
      simp only [FactOK, FactOKI, hv] at hf
      have hm : mem v (meet (F (f, .int)).range bound) := mem_meet hf.2 hb
      apply inEnv_update hE
      · simp only [FactOK, FactOKI, hv]; exact ⟨hf.1, hm⟩
      · intro hbot; simp only at hbot; rw [hbot] at hm; exact hm.elim
  | _ => exact hE

/-! ## Rationals (Q♯1–Q♯5) -/

theorem abs_le_magnitude {x : ℤ} {t : Ival} (h : mem x t) :
    ∃ m, magnitude t = some m ∧ |x| ≤ m := by
  cases t with
  | bot => exact h.elim
  | I lo hi =>
    refine ⟨_, rfl, ?_⟩
    obtain ⟨h1, h2⟩ := h
    rw [abs_le]
    constructor
    · have := neg_abs_le lo; have := le_max_left |lo| |hi|; linarith
    · have := le_abs_self hi; have := le_max_right |lo| |hi|; linarith

theorem fitsMag_abs {x : ℤ} {t : Ival} (h : mem x t) (hf : fitsMag t = true) : |x| ≤ maxI := by
  obtain ⟨m, hm, hx⟩ := abs_le_magnitude h
  simp only [fitsMag, hm, decide_eq_true_eq] at hf
  exact hx.trans hf

/-- **Q♯2** at work: if `rational_check` says impossible, the reduced result
fits. -/
theorem fitsQ_of_rationalCheck {N D : ℤ} {n d : Ival} (hN : mem N n) (hD : mem D d) (hD0 : D ≠ 0)
    (h : rationalCheck n d = .impossible) : FitsQ ((N : ℚ) / D) := by
  unfold rationalCheck at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true] at hc
  exact fitsQ_of_small N D hD0 (fitsMag_abs hN hc.1) (fitsMag_abs hD hc.2)

theorem rationalCheck_ne {N D : ℤ} {n d : Ival} (hN : mem N n) (hD : mem D d) (hD0 : D ≠ 0)
    (hq : ¬ FitsQ ((N : ℚ) / D)) : rationalCheck n d ≠ .impossible :=
  fun h => hq (fitsQ_of_rationalCheck hN hD hD0 h)

/-- The reduced numerator of `N / D` (`D > 0`) lies between 0 and `N`. -/
theorem num_between {N D : ℤ} (hD : 0 < D) :
    min 0 N ≤ ((N : ℚ) / D).num ∧ ((N : ℚ) / D).num ≤ max 0 N := by
  obtain ⟨h1, -⟩ := reduce_bounds N D hD.ne'
  have hs := num_sign N D hD
  rcases le_total 0 N with h | h
  · have hn := hs.mpr h
    rw [abs_of_nonneg hn, abs_of_nonneg h] at h1
    exact ⟨le_trans (min_le_left _ _) hn, h1.trans (le_max_right _ _)⟩
  · rcases eq_or_lt_of_le h with h' | h'
    · subst h'; simp
    · have hn : ((N : ℚ) / D).num < 0 := by
        by_contra hc; push Not at hc; have := hs.mp hc; omega
      rw [abs_of_neg hn, abs_of_neg h'] at h1
      exact ⟨le_trans (min_le_right _ _) (by omega), hn.le.trans (le_max_left _ _)⟩

theorem mem_aroundZero {x N : ℤ} {n : Ival} (hN : mem N n) (hx : min 0 N ≤ x ∧ x ≤ max 0 N) :
    mem x (aroundZero n) := by
  cases n with
  | bot => exact hN.elim
  | I lo hi =>
    obtain ⟨h1, h2⟩ := hN
    apply mem_ofWide
    · have := min_le_min_left 0 h1; rw [min_comm] at this; omega
    · have := max_le_max_left 0 h2; rw [max_comm 0 hi] at this; omega

theorem memQ_aroundZero_of_num {q : ℚ} {J : Ival} (h : mem q.num J) : memQ q (aroundZero J) := by
  cases J with
  | bot => exact h.elim
  | I lo hi =>
    obtain ⟨h1, h2⟩ := between_zero_num q
    obtain ⟨j1, j2⟩ := h
    apply memQ_ofWide
    · push_cast
      refine le_trans ?_ h1
      exact min_le_min (by exact_mod_cast j1) le_rfl |>.trans (le_of_eq (min_comm _ _))
    · push_cast
      refine h2.trans ?_
      exact (le_of_eq (max_comm _ _)).trans (max_le_max (by exact_mod_cast j2) le_rfl)

theorem mem_reducedNum {N D : ℤ} {n : Ival} (hN : mem N n) (hD : 0 < D)
    (hf : FitsQ ((N : ℚ) / D)) : mem ((N : ℚ) / D).num (reducedNum n) :=
  mem_clip (mem_aroundZero hN (num_between hD)) hf.1

theorem mem_symmetric {N D : ℤ} {n : Ival} (hN : mem N n) (hD : D ≠ 0)
    (hf : FitsQ ((N : ℚ) / D)) : mem ((N : ℚ) / D).num (symmetric n) := by
  obtain ⟨m, hm, hx⟩ := abs_le_magnitude hN
  obtain ⟨h1, -⟩ := reduce_bounds N D hD
  simp only [symmetric, hm]
  apply mem_clip _ hf.1
  have := abs_le.mp (h1.trans hx)
  exact mem_ofWide this.1 this.2

theorem mem_reducedDen {N D : ℤ} {d : Ival} (hD : mem D d) (hD0 : D ≠ 0)
    (hf : FitsQ ((N : ℚ) / D)) : mem (((N : ℚ) / D).den : ℤ) (reducedDen d) := by
  obtain ⟨m, hm, hx⟩ := abs_le_magnitude hD
  obtain ⟨-, h2⟩ := reduce_bounds N D hD0
  simp only [reducedDen, hm]
  exact mem_clip (mem_ofWide (den_ge_one _) (h2.trans hx)) hf.2

theorem fitsQ_min {x y : ℚ} (hx : FitsQ x) (hy : FitsQ y) : FitsQ (min x y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact hx
  · rw [min_eq_right h]; exact hy

theorem fitsQ_max {x y : ℚ} (hx : FitsQ x) (hy : FitsQ y) : FitsQ (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem fitsQ_intCast {x : ℤ} (h : Fits x) : FitsQ (x : ℚ) := by
  refine ⟨by simpa using h, ?_⟩
  simp only [Rat.den_intCast, Nat.cast_one]
  rw [fits_iff]; norm_num

theorem abs_le_far_of_fitsQ {q : ℚ} (h : FitsQ q) : |q| ≤ far := by
  obtain ⟨h1, h2⟩ := fitsQ_bounds h
  have : (maxI : ℚ) ≤ far := by norm_num [far, maxI]
  have : (minI : ℚ) ≥ -far := by norm_num [far, maxI, minI]
  rw [abs_le]; constructor <;> linarith

end PolicyAlgebra
