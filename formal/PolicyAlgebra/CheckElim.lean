import PolicyAlgebra.Soundness

/-!
# M4 · Node-specific S1: eliminating individual runtime checks

S1 (M3) states that a failure's *kind* is flagged somewhere among an
expression's checks. A compiler that removes runtime checks needs more: that
the check at the node where it would be performed can be removed on its own.
This module states and proves that form.

`optI`, `optB`, `optQ` evaluate an expression with every check that the
analysis marks `Impossible` *at its own node* removed:
* an arithmetic node whose overflow check is impossible returns the exact
  result without range-checking it, and one whose division check is
  impossible divides without testing the divisor;
* `mul_div` and rational operations likewise, check by check;
* a feature whose missing check is impossible is read without a presence
  test (a missing value would read as `0`);
* a random draw whose bound check is impossible draws without testing the
  bound.

The checks of a node are computed exactly as `absI`/`absB`/`absQ` compute
them, including the environment each subexpression is analysed under
(`and`'s right operand under `assume E l true`).

**Theorem S1-node** (`optI_eq`, `optB_eq`, `optQ_eq`): for every valuation in
`γ(E)` (and draws meeting their contract), the optimized evaluation equals
the checked evaluation, value or error. Removing any subset of the impossible
checks is therefore sound too: each removed check is individually
redundant. Specification: `docs/analysis.md` §6 (*Runtime checks*).
-/

set_option linter.unusedSectionVars false

namespace PolicyAlgebra

open Ival

/-- Every check of kind `k` at this node is `Impossible` (vacuously true if
the node has none), so the node's check of kind `k` may be removed. -/
def elim (k : Kind) (cs : List Check) : Bool := cs.all fun c => !(c.kind = k) || c.status = .impossible

theorem elim_iff (k : Kind) (cs : List Check) : elim k cs = true ↔ ¬ Flagged k cs := by
  simp only [elim, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, decide_eq_true_eq, Flagged, not_exists, not_and]
  constructor
  · intro h c hc hk hs; rcases h c hc with h | h
    · exact h hk
    · exact hs h
  · intro h c hc
    by_cases hk : c.kind = k
    · exact Or.inr (by by_contra hs; exact h c hc hk hs)
    · exact Or.inl hk

/-! ## Operations without their removed checks -/

def fitS (skip : Bool) (x : ℤ) : Except AErr ℤ := if skip then .ok x else fit x

def computeSkip (op : Arith) (z o : Bool) (x y : ℤ) : Except AErr ℤ :=
  match op with
  | .add => fitS o (x + y)
  | .sub => fitS o (x - y)
  | .mul => fitS o (x * y)
  | .divFloor => if z = false ∧ y = 0 then .error .divZero else fitS o (divRound .floor x y)
  | .divCeil => if z = false ∧ y = 0 then .error .divZero else fitS o (divRound .ceil x y)
  | .min => .ok (min x y)
  | .max => .ok (max x y)

def mulDivSkip (r : Rounding) (z o : Bool) (a b c : ℤ) : Except AErr ℤ :=
  if z = false ∧ c = 0 then .error .divZero else fitS o (divRound r (a * b) c)

def lowestS (skip : Bool) (q : ℚ) : Except AErr ℚ := if skip then .ok q else lowest q

def computeQSkip (op : RatOp) (z o : Bool) (x y : ℚ) : Except AErr ℚ :=
  match op with
  | .add => lowestS o (x + y)
  | .sub => lowestS o (x - y)
  | .mul => lowestS o (x * y)
  | .div => if z = false ∧ y = 0 then .error .divZero else lowestS o (x / y)
  | .min => .ok (min x y)
  | .max => .ok (max x y)

theorem fitS_eq {o : Bool} {x : ℤ} (h : o = true → fit x ≠ .error .overflow) : fitS o x = fit x := by
  cases o with
  | false => rfl
  | true =>
    have := h rfl
    simp only [fitS, ↓reduceIte]
    unfold fit at this ⊢
    by_cases hf : Fits x
    · simp [hf]
    · simp [hf] at this

theorem lowestS_eq {o : Bool} {q : ℚ} (h : o = true → lowest q ≠ .error .overflow) :
    lowestS o q = lowest q := by
  cases o with
  | false => rfl
  | true =>
    have := h rfl
    simp only [lowestS, ↓reduceIte]
    unfold lowest at this ⊢
    by_cases hf : FitsQ q
    · simp [hf]
    · simp [hf] at this

/-- Removing checks that cannot fire changes nothing. -/
theorem computeSkip_eq {op : Arith} {z o : Bool} {x y : ℤ}
    (hz : z = true → compute op x y ≠ .error .divZero)
    (ho : o = true → compute op x y ≠ .error .overflow) :
    computeSkip op z o x y = compute op x y := by
  cases op <;> simp only [computeSkip, compute] at hz ho ⊢
  all_goals first
    | exact fitS_eq ho
    | (by_cases hy : y = 0
       · cases z with
         | false => simp [hy]
         | true => simp [hy] at hz
       · simp only [hy, and_false, ↓reduceIte] at ho ⊢
         exact fitS_eq ho)

theorem mulDivSkip_eq {r : Rounding} {z o : Bool} {a b c : ℤ}
    (hz : z = true → mulDiv r a b c ≠ .error .divZero)
    (ho : o = true → mulDiv r a b c ≠ .error .overflow) :
    mulDivSkip r z o a b c = mulDiv r a b c := by
  unfold mulDivSkip
  unfold mulDiv at hz ho ⊢
  by_cases hc : c = 0
  · cases z with
    | false => simp [hc]
    | true => simp [hc] at hz
  · simp only [hc, and_false, ↓reduceIte] at ho ⊢
    exact fitS_eq ho

theorem computeQSkip_eq {op : RatOp} {z o : Bool} {x y : ℚ}
    (hz : z = true → computeQ op x y ≠ .error .divZero)
    (ho : o = true → computeQ op x y ≠ .error .overflow) :
    computeQSkip op z o x y = computeQ op x y := by
  cases op <;> simp only [computeQSkip, computeQ] at hz ho ⊢
  · exact lowestS_eq ho
  · exact lowestS_eq ho
  · exact lowestS_eq ho
  · by_cases hy : y = 0
    · cases z with
      | false => simp [hy]
      | true => simp [hy] at hz
    · simp only [hy, and_false, ↓reduceIte] at ho ⊢
      exact lowestS_eq ho

/-! ## The optimized evaluator -/

/-- The checks of an arithmetic node (`arithAbs`). -/
def arithChecks (E : AEnv) (op : Arith) (l r : IExpr) : List Check :=
  (arithAbs op (absI E l).v (absI E r).v).2

def mulDivChecks (E : AEnv) (r : Rounding) (a b c : IExpr) : List Check :=
  [⟨.divZero, zeroCheck (absI E c).v⟩,
    ⟨.overflow, overflowCheck (div r (mul (absI E a).v (absI E b).v) (absI E c).v)⟩]

def boundChecks (E : AEnv) (b : IExpr) : List Check :=
  [⟨.invalidBound, nonnegCheck (sub (absI E b).v (point 1))⟩]

def ratChecks (E : AEnv) (op : RatOp) (l r : QExpr) : List Check :=
  (ratOp op (absQ E l).v (absQ E r).v).2.1

mutual
/-- Integer evaluation with every check proved impossible at its node removed. -/
def optI (E : AEnv) (ρ : Valuation) : IExpr → Except Err ℤ
  | .lit n => .ok n
  | .feat f =>
    if (lookup E (f, .int)).missing = false then .ok ((ρ.int f).getD 0)
    else
      match ρ.int f with
      | some v => .ok v
      | none => .error (.missing f)
  | .arith op l r =>
    match optI E ρ l with
    | .error e => .error e
    | .ok x =>
      match optI E ρ r with
      | .error e => .error e
      | .ok y =>
        liftA (computeSkip op (elim .divZero (arithChecks E op l r))
          (elim .overflow (arithChecks E op l r)) x y)
  | .uniform st s b =>
    match optI E ρ s with
    | .error e => .error e
    | .ok sv =>
      match optI E ρ b with
      | .error e => .error e
      | .ok bv =>
        if elim .invalidBound (boundChecks E b) = false ∧ bv ≤ 0 then .error .invalidBound
        else .ok (ρ.draw sv st bv)
  | .round r q =>
    match optQ E ρ q with
    | .error e => .error e
    | .ok x => .ok (roundQ r x)
  | .mulDiv r a b c =>
    match optI E ρ a with
    | .error e => .error e
    | .ok x =>
      match optI E ρ b with
      | .error e => .error e
      | .ok y =>
        match optI E ρ c with
        | .error e => .error e
        | .ok z =>
          liftA (mulDivSkip r (elim .divZero (mulDivChecks E r a b c))
            (elim .overflow (mulDivChecks E r a b c)) x y z)

/-- Boolean evaluation with the impossible checks removed. -/
def optB (E : AEnv) (ρ : Valuation) : BExpr → Except Err Bool
  | .lit b => .ok b
  | .feat f =>
    if (lookup E (f, .bool)).missing = false then .ok ((ρ.bool f).getD false)
    else
      match ρ.bool f with
      | some v => .ok v
      | none => .error (.missing f)
  | .cmp op l r =>
    match optI E ρ l with
    | .error e => .error e
    | .ok x =>
      match optI E ρ r with
      | .error e => .error e
      | .ok y => .ok (op.eval x y)
  | .and l r =>
    match optB E ρ l with
    | .error e => .error e
    | .ok false => .ok false
    | .ok true => optB (assume E l true) ρ r
  | .or l r =>
    match optB E ρ l with
    | .error e => .error e
    | .ok true => .ok true
    | .ok false => optB (assume E l false) ρ r
  | .not a =>
    match optB E ρ a with
    | .error e => .error e
    | .ok v => .ok (!v)
  | .ratCmp op l r =>
    match optQ E ρ l with
    | .error e => .error e
    | .ok x =>
      match optQ E ρ r with
      | .error e => .error e
      | .ok y => .ok (op.eval x y)

/-- Rational evaluation with the impossible checks removed. -/
def optQ (E : AEnv) (ρ : Valuation) : QExpr → Except Err ℚ
  | .ofInt a =>
    match optI E ρ a with
    | .error e => .error e
    | .ok x => .ok (x : ℚ)
  | .arith op l r =>
    match optQ E ρ l with
    | .error e => .error e
    | .ok x =>
      match optQ E ρ r with
      | .error e => .error e
      | .ok y =>
        liftA (computeQSkip op (elim .divZero (ratChecks E op l r))
          (elim .overflow (ratChecks E op l r)) x y)
end

/-! ## S1-node -/

theorem not_flagged_of_elim {k : Kind} {cs : List Check} (h : elim k cs = true) : ¬ Flagged k cs :=
  (elim_iff k cs).1 h

variable {ρ : Valuation} (hd : ρ.DrawOK)

include hd in
mutual
/-- **S1-node** for integer expressions. -/
theorem optI_eq : ∀ (e : IExpr) (E : AEnv), WFI e → InEnv ρ E → optI E ρ e = evalI ρ e
  | .lit n, E, _, _ => rfl
  | .feat f, E, _, hE => by
    obtain ⟨F, rfl⟩ := inEnv_some hE
    have hf := hE (f, .int)
    simp only [FactOK, FactOKI] at hf
    simp only [optI, evalI]
    by_cases hm : (lookup (some F) (f, .int)).missing = false
    · rw [ite_eq_left hm]
      have hm' : (F (f, .int)).missing = false := hm
      cases hv : ρ.int f with
      | none => rw [hv] at hf; simp [hm'] at hf
      | some v => rfl
    · rw [ite_eq_right hm]
      cases ρ.int f <;> rfl
  | .arith op l r, E, hwf, hE => by
    have il := optI_eq l E hwf.1 hE
    have ir := optI_eq r E hwf.2 hE
    have sl := soundI hd l E hwf.1 hE
    have sr := soundI hd r E hwf.2 hE
    simp only [optI, evalI, il, ir]
    cases hl : evalI ρ l with
    | error e => rfl
    | ok x =>
      cases hr : evalI ρ r with
      | error e => rfl
      | ok y =>
        rw [hl] at sl; rw [hr] at sr
        simp only
        rw [computeSkip_eq]
        · intro hz hc
          exact not_flagged_of_elim hz (arith_err (e := .divZero) sr.1 sl.2 sr.2 hc)
        · intro ho hc
          exact not_flagged_of_elim ho (arith_err (e := .overflow) sr.1 sl.2 sr.2 hc)
  | .uniform st s b, E, hwf, hE => by
    have is := optI_eq s E hwf.1 hE
    have ib := optI_eq b E hwf.2 hE
    have sb := soundI hd b E hwf.2 hE
    obtain ⟨F, rfl⟩ := inEnv_some hE
    simp only [optI, evalI, is, ib]
    cases hs : evalI ρ s with
    | error e => rfl
    | ok sv =>
      cases hb : evalI ρ b with
      | error e => rfl
      | ok bv =>
        rw [hb] at sb
        simp only
        by_cases hneg : bv ≤ 0
        · have hne : elim .invalidBound (boundChecks (some F) b) = false := by
            cases h : elim .invalidBound (boundChecks (some F) b)
            · rfl
            · exfalso
              exact not_flagged_of_elim h ⟨_, List.mem_singleton_self _, rfl,
                nonnegCheck_ne (mem_sub sb.2 (mem_point 1)) (by omega)⟩
          simp [hne, hneg]
        · simp [hneg]
  | .round r q, E, hwf, hE => by
    have iq := optQ_eq q E hwf hE
    simp only [optI, evalI]
    rw [iq]
    cases evalQ ρ q <;> rfl
  | .mulDiv r a b c, E, hwf, hE => by
    have ia := optI_eq a E hwf.1 hE
    have ib := optI_eq b E hwf.2.1 hE
    have ic := optI_eq c E hwf.2.2 hE
    have sa := soundI hd a E hwf.1 hE
    have sb := soundI hd b E hwf.2.1 hE
    have sc := soundI hd c E hwf.2.2 hE
    simp only [optI, evalI, ia, ib, ic]
    cases ha : evalI ρ a with
    | error e => rfl
    | ok x =>
      cases hb : evalI ρ b with
      | error e => rfl
      | ok y =>
        cases hc : evalI ρ c with
        | error e => rfl
        | ok z =>
          rw [ha] at sa; rw [hb] at sb; rw [hc] at sc
          simp only
          rw [mulDivSkip_eq]
          · intro hz hm
            exact not_flagged_of_elim hz (mulDiv_err (e := .divZero) sa.2 sb.2 sc.2 sc.1 hm)
          · intro ho hm
            exact not_flagged_of_elim ho (mulDiv_err (e := .overflow) sa.2 sb.2 sc.2 sc.1 hm)

/-- **S1-node** for Boolean expressions. -/
theorem optB_eq : ∀ (e : BExpr) (E : AEnv), WFB e → InEnv ρ E → optB E ρ e = evalB ρ e
  | .lit b, E, _, _ => rfl
  | .feat f, E, _, hE => by
    obtain ⟨F, rfl⟩ := inEnv_some hE
    have hf := hE (f, .bool)
    simp only [FactOK, FactOKB] at hf
    simp only [optB, evalB]
    by_cases hm : (lookup (some F) (f, .bool)).missing = false
    · rw [ite_eq_left hm]
      have hm' : (F (f, .bool)).missing = false := hm
      cases hv : ρ.bool f with
      | none => rw [hv] at hf; simp [hm'] at hf
      | some v => rfl
    · rw [ite_eq_right hm]
      cases ρ.bool f <;> rfl
  | .cmp op l r, E, hwf, hE => by
    simp only [optB, evalB, optI_eq l E hwf.1 hE, optI_eq r E hwf.2 hE]
    cases evalI ρ l <;> cases evalI ρ r <;> rfl
  | .and l r, E, hwf, hE => by
    have il := optB_eq l E hwf.1 hE
    simp only [optB, evalB, il]
    cases hl : evalB ρ l with
    | error e => rfl
    | ok v =>
      cases v with
      | false => rfl
      | true => exact optB_eq r _ hwf.2 (assumeSound hd l E true hwf.1 hE hl)
  | .or l r, E, hwf, hE => by
    have il := optB_eq l E hwf.1 hE
    simp only [optB, evalB, il]
    cases hl : evalB ρ l with
    | error e => rfl
    | ok v =>
      cases v with
      | true => rfl
      | false => exact optB_eq r _ hwf.2 (assumeSound hd l E false hwf.1 hE hl)
  | .not a, E, hwf, hE => by
    simp only [optB, evalB, optB_eq a E hwf hE]
    cases evalB ρ a <;> rfl
  | .ratCmp op l r, E, hwf, hE => by
    simp only [optB, evalB, optQ_eq l E hwf.1 hE, optQ_eq r E hwf.2 hE]
    cases evalQ ρ l <;> cases evalQ ρ r <;> rfl

/-- **S1-node** for rational expressions. -/
theorem optQ_eq : ∀ (e : QExpr) (E : AEnv), WFQ e → InEnv ρ E → optQ E ρ e = evalQ ρ e
  | .ofInt a, E, hwf, hE => by
    simp only [optQ, evalQ, optI_eq a E hwf hE]
    cases evalI ρ a <;> rfl
  | .arith op l r, E, hwf, hE => by
    have il := optQ_eq l E hwf.1 hE
    have ir := optQ_eq r E hwf.2 hE
    have sl := soundQ hd l E hwf.1 hE
    have sr := soundQ hd r E hwf.2 hE
    simp only [optQ, evalQ, il, ir]
    cases hl : evalQ ρ l with
    | error e => rfl
    | ok x =>
      cases hr : evalQ ρ r with
      | error e => rfl
      | ok y =>
        rw [hl] at sl; rw [hr] at sr
        have hs := (ratOp_sound op sl.1 sr.1 sl.2 sr.2).2
        simp only
        rw [computeQSkip_eq]
        · intro hz hc; exact not_flagged_of_elim hz (hs _ hc)
        · intro ho hc; exact not_flagged_of_elim ho (hs _ hc)
end

end PolicyAlgebra
