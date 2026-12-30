import PolicyAlgebra.Soundness

/-!
# M3 · Bit widths (W1)

Specification: `docs/analysis.md` §7. `trace*` lists every value an
evaluation computes that the OCaml analysis widens over: literals, feature
values, the exact result of each integer operation before its overflow check,
`mul_div` products and quotients, draws, roundings, the unreduced numerator
and denominator of each rational operation, reduced results, and the cross
products of rational comparisons. **W1** says each fits in the reported width.
-/

namespace PolicyAlgebra

open Ival

/-- `v` fits in the width `W`. -/
def Covered (W : Option ℕ) (v : ℤ) : Prop := ∃ w, W = some w ∧ SFits w v

theorem covered_maxW_left {W : Option ℕ} (W' : Option ℕ) {v : ℤ} (h : Covered W v) :
    Covered (maxW W W') v := by
  obtain ⟨w, rfl, h⟩ := h
  cases W' with
  | none => exact ⟨w, rfl, h⟩
  | some w' => exact ⟨max w w', rfl, sfits_mono (le_max_left _ _) h⟩

theorem covered_maxW_right (W : Option ℕ) {W' : Option ℕ} {v : ℤ} (h : Covered W' v) :
    Covered (maxW W W') v := by
  obtain ⟨w, rfl, h⟩ := h
  cases W with
  | none => exact ⟨w, rfl, h⟩
  | some w' => exact ⟨max w' w, rfl, sfits_mono (le_max_right _ _) h⟩

theorem covered_of_mem {v : ℤ} {t : Ival} (h : mem v t) : Covered t.width v := by
  obtain ⟨w, hw, h⟩ := sfits_width_of_mem h; exact ⟨w, hw, h⟩

theorem covered_width2_left {v : ℤ} {a : Ival} (b : Ival) (h : mem v a) : Covered (width2 a b) v :=
  covered_maxW_left _ (covered_of_mem h)

theorem covered_width2_right {v : ℤ} (a : Ival) {b : Ival} (h : mem v b) : Covered (width2 a b) v :=
  covered_maxW_right _ (covered_of_mem h)

/-! ## Traces -/

variable (ρ : Valuation)

/-- The unreduced numerator and denominator of a rational operation. -/
def unreduced : RatOp → ℚ → ℚ → List ℤ
  | .add, x, y => [x.num * y.den + y.num * x.den, x.den * y.den]
  | .sub, x, y => [x.num * y.den - y.num * x.den, x.den * y.den]
  | .mul, x, y => [x.num * y.num, x.den * y.den]
  | .div, x, y => if y = 0 then [] else [x.num * y.den, x.den * y.num]
  | .min, _, _ => []
  | .max, _, _ => []

mutual
def traceI : IExpr → List ℤ
  | .lit n => [n]
  | .feat f => match ρ.int f with
    | some v => [v]
    | none => []
  | .arith op a b => traceI a ++ traceI b ++
    match evalI ρ a, evalI ρ b with
    | .ok x, .ok y => (match exact op x y with
      | some v => [v]
      | none => [])
    | _, _ => []
  | .uniform st s b => traceI s ++ traceI b ++
    match evalI ρ (.uniform st s b) with
    | .ok v => [v]
    | .error _ => []
  | .round r q => traceQ q ++
    match evalQ ρ q with
    | .ok x => [roundQ r x]
    | .error _ => []
  | .mulDiv r a b c => traceI a ++ traceI b ++ traceI c ++
    match evalI ρ a, evalI ρ b, evalI ρ c with
    | .ok x, .ok y, .ok z => x * y :: (if z = 0 then [] else [divRound r (x * y) z])
    | _, _, _ => []

def traceB : BExpr → List ℤ
  | .lit _ => []
  | .feat _ => []
  | .cmp _ a b => traceI a ++ traceI b
  | .and a b => traceB a ++ (if evalB ρ a = .ok true then traceB b else [])
  | .or a b => traceB a ++ (if evalB ρ a = .ok false then traceB b else [])
  | .not a => traceB a
  | .ratCmp _ a b => traceQ a ++ traceQ b ++
    match evalQ ρ a, evalQ ρ b with
    | .ok x, .ok y => [x.num * y.den, y.num * x.den]
    | _, _ => []

def traceQ : QExpr → List ℤ
  | .ofInt a => traceI a
  | .arith op a b => traceQ a ++ traceQ b ++
    match evalQ ρ a, evalQ ρ b with
    | .ok x, .ok y => unreduced op x y ++
      (match computeQ op x y with
       | .ok v => [v.num, v.den]
       | .error _ => [])
    | _, _ => []
end

/-! ## Operator lemmas -/

theorem exact_mem {op : Arith} {x y v : ℤ} {a b : Ival} (hx : Fits x) (hy : Fits y)
    (ha : mem x a) (hb : mem y b) (h : exact op x y = some v) :
    mem v (arithAbs op a b).1 ∧ ((arithAbs op a b).2 = [] → Fits v) := by
  cases op <;> simp only [exact, arithAbs] at h ⊢
  · cases h; exact ⟨mem_add ha hb, by simp⟩
  · cases h; exact ⟨mem_sub ha hb, by simp⟩
  · cases h; exact ⟨mem_min ha hb, fun _ => ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩⟩
  · cases h; exact ⟨mem_max ha hb, fun _ => ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩⟩
  · cases h; exact ⟨mem_mul ha hb, by simp⟩
  · split_ifs at h with hy0; cases h; exact ⟨mem_div _ ha hb hy0 hy, by simp⟩
  · split_ifs at h with hy0; cases h; exact ⟨mem_div _ ha hb hy0 hy, by simp⟩

/-- The unreduced pair of a rational operation lies in the analysis's
unreduced width. -/
theorem ratOp_unreduced (op : RatOp) {x y : ℚ} {qa qb : QAbs} (ha : QAbs.Mem x qa)
    (hb : QAbs.Mem y qb) : ∀ u ∈ unreduced op x y, Covered (ratOp op qa qb).2.2 u := by
  have hnb : ¬ (qa.value = bot ∨ qb.value = bot) := by
    rintro (h | h)
    · have := ha.1; rw [h] at this; exact this
    · have := hb.1; rw [h] at this; exact this
  obtain ⟨-, han, had⟩ := ha
  obtain ⟨-, hbn, hbd⟩ := hb
  unfold ratOp
  simp only [hnb, ↓reduceIte]
  intro u hu
  cases op <;> simp only [unreduced, List.mem_cons, List.mem_nil_iff, or_false] at hu
  · rcases hu with rfl | rfl
    · exact covered_width2_left _ (mem_add (mem_mul han hbd) (mem_mul hbn had))
    · exact covered_width2_right _ (mem_mul had hbd)
  · rcases hu with rfl | rfl
    · exact covered_width2_left _ (mem_sub (mem_mul han hbd) (mem_mul hbn had))
    · exact covered_width2_right _ (mem_mul had hbd)
  · rcases hu with rfl | rfl
    · exact covered_width2_left _ (mem_mul han hbn)
    · exact covered_width2_right _ (mem_mul had hbd)
  · split_ifs at hu with hy0
    · simp at hu
    · have hz : ¬ isPointZero qb.num := fun hz =>
        hy0 (Rat.num_eq_zero.mp (eq_zero_of_isPointZero hbn hz))
      simp only [hz, ↓reduceIte]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl
      · exact covered_width2_left _ (mem_mul han hbd)
      · exact covered_width2_right _ (mem_mul had hbn)

/-! ## W1 -/

variable {ρ} (hd : ρ.DrawOK)

include hd in
mutual
/-- **W1** for integer expressions. -/
theorem widthI : ∀ (e : IExpr) (E : AEnv), WFI e → InEnv ρ E →
    ∀ v ∈ traceI ρ e, Covered (absI E e).width v
  | .lit n, E, _, hE, v, hv => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [traceI, List.mem_singleton] at hv; subst hv
      simp only [absI, reduceCtorEq, ↓reduceIte]
      exact covered_of_mem (mem_point _)
  | .feat f, E, _, hE, v, hv => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      have hf := hE (f, .int)
      simp only [FactOK, FactOKI] at hf
      simp only [traceI] at hv
      cases h : ρ.int f with
      | none => rw [h] at hv; simp at hv
      | some w =>
        rw [h] at hv hf
        simp only [List.mem_singleton] at hv; subst hv
        simp only [absI, lookup_some, nodeW_some]
        exact covered_of_mem (mem_clip hf.2 hf.1)
  | .arith op l r, E, hwf, hE, v, hv => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [traceI, List.mem_append] at hv
      simp only [absI, nodeW_some]
      rcases hv with (hv | hv) | hv
      · exact covered_maxW_left _ (covered_maxW_left _ (widthI l _ hwf.1 hE v hv))
      · exact covered_maxW_left _ (covered_maxW_right _ (widthI r _ hwf.2 hE v hv))
      · have sl := soundI hd l _ hwf.1 hE
        have sr := soundI hd r _ hwf.2 hE
        cases hl : evalI ρ l with
        | error e => rw [hl] at hv; simp at hv
        | ok x =>
          cases hr : evalI ρ r with
          | error e => rw [hl, hr] at hv; simp at hv
          | ok y =>
            rw [hl, hr] at hv
            rw [hl] at sl; rw [hr] at sr
            cases hx : exact op x y with
            | none => simp [hx] at hv
            | some w =>
              simp only [hx, List.mem_singleton] at hv; subst hv
              obtain ⟨hm, hfit⟩ := exact_mem sl.1 sr.1 sl.2 sr.2 hx
              apply covered_maxW_right
              by_cases he : (arithAbs op (absI (some F) l).v (absI (some F) r).v).2 = []
              · exact covered_maxW_left _ (covered_of_mem (mem_clip hm (hfit he)))
              · simp only [he, ↓reduceIte]
                exact covered_maxW_right _ (covered_maxW_right _ (covered_of_mem hm))
  | .uniform st s b, E, hwf, hE, v, hv => by
      have su := soundI hd (.uniform st s b) E hwf hE
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [traceI, List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · simp only [absI]
        exact covered_maxW_left _ (covered_maxW_left _ (widthI s _ hwf.1 hE v hv))
      · simp only [absI]
        exact covered_maxW_left _ (covered_maxW_right _ (widthI b _ hwf.2 hE v hv))
      · cases hu : evalI ρ (.uniform st s b) with
        | error e => rw [hu] at hv; simp at hv
        | ok w =>
          rw [hu] at hv su
          simp only [List.mem_singleton] at hv; subst hv
          have := covered_of_mem su.2
          simp only [absI, nodeW_some] at this ⊢
          exact covered_maxW_right _ this
  | .round r q, E, hwf, hE, v, hv => by
      have sq := soundQ hd q E hwf hE
      simp only [traceI, List.mem_append] at hv
      simp only [absI]
      rcases hv with hv | hv
      · exact covered_maxW_left _ (widthQ q _ hwf hE v hv)
      · cases hq : evalQ ρ q with
        | error e => rw [hq] at hv; simp at hv
        | ok x =>
          rw [hq] at hv sq
          simp only [List.mem_singleton] at hv; subst hv
          apply covered_maxW_right
          obtain ⟨-, hm, -, -⟩ := sq
          cases hval : (absQ E q).v.value with
          | bot => rw [hval] at hm; exact hm.elim
          | I lo hi =>
            rw [hval] at hm
            exact covered_of_mem (roundQ_between r hm.1 hm.2)
  | .mulDiv r a b c, E, hwf, hE, v, hv => by
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [traceI, List.mem_append] at hv
      simp only [absI, nodeW_some]
      rcases hv with ((hv | hv) | hv) | hv
      · exact covered_maxW_left _ (covered_maxW_left _ (covered_maxW_left _
          (widthI a _ hwf.1 hE v hv)))
      · exact covered_maxW_left _ (covered_maxW_left _ (covered_maxW_right _
          (widthI b _ hwf.2.1 hE v hv)))
      · exact covered_maxW_left _ (covered_maxW_right _ (widthI c _ hwf.2.2 hE v hv))
      · have sa := soundI hd a _ hwf.1 hE
        have sb := soundI hd b _ hwf.2.1 hE
        have sc := soundI hd c _ hwf.2.2 hE
        cases ha : evalI ρ a with
        | error e => rw [ha] at hv; simp at hv
        | ok x =>
          cases hb : evalI ρ b with
          | error e => rw [ha, hb] at hv; simp at hv
          | ok y =>
            cases hc : evalI ρ c with
            | error e => rw [ha, hb, hc] at hv; simp at hv
            | ok z =>
              rw [ha, hb, hc] at hv
              rw [ha] at sa; rw [hb] at sb; rw [hc] at sc
              have hp := mem_mul sa.2 sb.2
              apply covered_maxW_right
              apply covered_maxW_right
              simp only [List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact covered_width2_left _ hp
              · split_ifs at hv with hz0
                · simp at hv
                · simp only [List.mem_singleton] at hv; subst hv
                  exact covered_width2_right _ (mem_div r hp sc.2 hz0 sc.1)

/-- **W1** for Boolean expressions. -/
theorem widthB : ∀ (e : BExpr) (E : AEnv), WFB e → InEnv ρ E →
    ∀ v ∈ traceB ρ e, Covered (absB E e).width v
  | .lit _, _, _, _, v, hv => by simp [traceB] at hv
  | .feat _, _, _, _, v, hv => by simp [traceB] at hv
  | .cmp op l r, E, hwf, hE, v, hv => by
      simp only [traceB, List.mem_append] at hv
      simp only [absB]
      rcases hv with hv | hv
      · exact covered_maxW_left _ (widthI l E hwf.1 hE v hv)
      · exact covered_maxW_right _ (widthI r E hwf.2 hE v hv)
  | .and l r, E, hwf, hE, v, hv => by
      simp only [traceB, List.mem_append] at hv
      simp only [absB]
      rcases hv with hv | hv
      · exact covered_maxW_left _ (widthB l E hwf.1 hE v hv)
      · split_ifs at hv with hl
        · exact covered_maxW_right _
            (widthB r _ hwf.2 (assumeSound hd l E true hwf.1 hE hl) v hv)
        · simp at hv
  | .or l r, E, hwf, hE, v, hv => by
      simp only [traceB, List.mem_append] at hv
      simp only [absB]
      rcases hv with hv | hv
      · exact covered_maxW_left _ (widthB l E hwf.1 hE v hv)
      · split_ifs at hv with hl
        · exact covered_maxW_right _
            (widthB r _ hwf.2 (assumeSound hd l E false hwf.1 hE hl) v hv)
        · simp at hv
  | .not l, E, hwf, hE, v, hv => by
      simp only [traceB] at hv
      simp only [absB]
      exact widthB l E hwf hE v hv
  | .ratCmp op l r, E, hwf, hE, v, hv => by
      simp only [traceB, List.mem_append] at hv
      simp only [absB]
      rcases hv with (hv | hv) | hv
      · exact covered_maxW_left _ (covered_maxW_left _ (widthQ l E hwf.1 hE v hv))
      · exact covered_maxW_left _ (covered_maxW_right _ (widthQ r E hwf.2 hE v hv))
      · have sl := soundQ hd l E hwf.1 hE
        have sr := soundQ hd r E hwf.2 hE
        cases hl : evalQ ρ l with
        | error e => rw [hl] at hv; simp at hv
        | ok x =>
          cases hr : evalQ ρ r with
          | error e => rw [hl, hr] at hv; simp at hv
          | ok y =>
            rw [hl, hr] at hv
            rw [hl] at sl; rw [hr] at sr
            apply covered_maxW_right
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl
            · exact covered_width2_left _ (mem_mul sl.2.2.1 sr.2.2.2)
            · exact covered_width2_right _ (mem_mul sr.2.2.1 sl.2.2.2)

/-- **W1** for rational expressions. -/
theorem widthQ : ∀ (e : QExpr) (E : AEnv), WFQ e → InEnv ρ E →
    ∀ v ∈ traceQ ρ e, Covered (absQ E e).width v
  | .ofInt a, E, hwf, hE, v, hv => by
      simp only [traceQ] at hv
      simp only [absQ]
      exact widthI a E hwf hE v hv
  | .arith op l r, E, hwf, hE, v, hv => by
      have sq := soundQ hd (.arith op l r) E hwf hE
      obtain ⟨F, rfl⟩ := inEnv_some hE
      simp only [traceQ, List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · simp only [absQ]
        exact covered_maxW_left _ (covered_maxW_left _ (widthQ l _ hwf.1 hE v hv))
      · simp only [absQ]
        exact covered_maxW_left _ (covered_maxW_right _ (widthQ r _ hwf.2 hE v hv))
      · have sl := soundQ hd l _ hwf.1 hE
        have sr := soundQ hd r _ hwf.2 hE
        cases hl : evalQ ρ l with
        | error e => rw [hl] at hv; simp at hv
        | ok x =>
          cases hr : evalQ ρ r with
          | error e => rw [hl, hr] at hv; simp at hv
          | ok y =>
            rw [hl, hr] at hv
            rw [hl] at sl; rw [hr] at sr
            simp only [List.mem_append] at hv
            rcases hv with hv | hv
            · simp only [absQ, nodeW_some]
              apply covered_maxW_right
              apply covered_maxW_left
              exact covered_maxW_right _ (ratOp_unreduced op sl.2 sr.2 v hv)
            · cases hc : computeQ op x y with
              | error e => rw [hc] at hv; simp at hv
              | ok w =>
                rw [hc] at hv
                have hev : evalQ ρ (.arith op l r) = .ok w := by
                  simp only [evalQ, hl, hr, hc, liftA]
                rw [hev] at sq
                obtain ⟨-, -, hn, hdn⟩ := sq
                simp only [absQ, nodeW_some] at hn hdn ⊢
                apply covered_maxW_right
                apply covered_maxW_left
                apply covered_maxW_left
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl
                · exact covered_width2_left _ hn
                · exact covered_width2_right _ hdn
end

end PolicyAlgebra
