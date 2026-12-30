import PolicyAlgebra.Width
import PolicyAlgebra.Compose

/-!
# Boundary cases and counterexamples

Concrete instances that pin down where a law stops holding. Each one matches a
documented counterexample or limitation:

* **C9, C10, C11** (`docs/stateful-semantics.md` §6): `seq` and `all` differ
  without non-interference, and `when` does not distribute over `seq`.
* **L2** (`docs/analysis.md` §9): the analysis treats repeated reads as
  independent, so `a − a` gets a possible overflow that never happens.
* **Missing feature**: a feature that may be missing is flagged, and missing
  values do fail evaluation.

Arithmetic boundary cases are in `Arith.lean` (`div_min_int_neg_one`,
`div_by_zero_first`, …) and `Rational.lean` (`c16`, `ratio_zero`). The
counterexample to the unconditioned law W is `wide_cross_bound_unconditioned`.
-/

namespace PolicyAlgebra.Examples

open PolicyAlgebra

/-! ## A two-register memory -/

inductive R
  | a
  | b
  deriving DecidableEq, Repr

abbrev Mem := R → ℤ

def L : Lens Mem R ℤ :=
  ⟨fun m c => m c, fun m c v => fun c' => if c' = c then v else m c'⟩

theorem L_laws : LensLaws L where
  get_set := by intro m c v; simp [L]
  get_set_other := by intro m c c' v h; simp [L, Ne.symm h]
  set_set := by intro m c v v'; funext x; simp only [L]; split_ifs <;> rfl
  set_comm := by
    intro m c c' v v' h; funext x; simp only [L]
    by_cases h1 : x = c' <;> by_cases h2 : x = c <;> simp_all

def sys : Sys Mem R R ℤ Unit Unit := ⟨L, id, fun T _ => T, fun _ => []⟩

abbrev T := Tr Unit Mem Unit Unit R R ℤ Unit

def rd (c : R) : Reader Unit Mem Unit Unit ℤ R := ⟨fun env => .ok (env.m c), .within [c]⟩

def lit (v : ℤ) : Reader Unit Mem Unit Unit ℤ R := ⟨fun _ => .ok v, .within []⟩

def lt (c : R) (k : ℤ) : Reader Unit Mem Unit Unit Bool R :=
  ⟨fun env => .ok (decide (env.m c < k)), .within [c]⟩

/-- `a = 1, b = 2`. -/
def m0 : Mem := fun | .a => 1 | .b => 2

def env0 : Env Unit Mem Unit := ⟨(), m0, ()⟩

/-! ## C9: `seq` copies, `all` swaps -/

theorem c9_seq :
    delta sys (.seq (.set .a (rd .b)) (.set .b (rd .a)) : T) env0 = .ok [(.a, 2), (.b, 2)] := by
  rfl

theorem c9_all :
    delta sys (.all [.set .a (rd .b), .set .b (rd .a)] : T) env0 = .ok [(.a, 2), (.b, 1)] := by
  rfl

/-- The two sides of P3/T5 differ, because the left side writes what the
right side reads: non-interference is needed. -/
theorem c9_interferes :
    ¬ NonInterfering sys (.set .a (rd .b) : T) (.set .b (rd .a)) := by
  simp [NonInterfering, FP.Disjoint, writes, reads, rd, FP.union, sys]

/-! ## C10: overwrite versus conflict -/

theorem c10_seq :
    delta sys (.seq (.set .a (lit 1)) (.set .a (lit 2)) : T) env0 = .ok [(.a, 2)] := by
  rfl

theorem c10_all :
    delta sys (.all [.set .a (lit 1), .set .a (lit 2)] : T) env0 = .error (.conflict .a) := by
  rfl

/-! ## C11: `when` does not distribute over `seq` -/

theorem c11_guarded :
    delta sys (.when (lt .a 2) (.seq (.set .a (lit 5)) (.set .b (lit 9))) : T) env0 =
      .ok [(.a, 5), (.b, 9)] := by
  rfl

theorem c11_distributed :
    delta sys (.seq (.when (lt .a 2) (.set .a (lit 5))) (.when (lt .a 2) (.set .b (lit 9))) : T)
      env0 = .ok [(.a, 5)] := by
  rfl

/-! ## L2: repeated reads are treated as independent -/

def a64 : IExpr := .feat "a"

/-- A contract: `a` is present and any 64-bit integer. -/
def contracts : Key → Option Contract := fun _ => some ⟨none, false⟩

/-- The analysis reports a possible overflow for `a − a` (the two feature
reads carry `Impossible` missing checks) … -/
theorem l2_flagged :
    (absI (topEnv contracts) (.arith .sub a64 a64)).checks =
      [⟨.missing, .impossible⟩, ⟨.missing, .impossible⟩, ⟨.overflow, .possible⟩] := by
  decide

/-- … although it never happens. -/
theorem l2_never_fails (ρ : Valuation) (v : ℤ) (hv : ρ.int "a" = some v) :
    evalI ρ (.arith .sub a64 a64) = .ok 0 := by
  have h0 : fit 0 = .ok 0 := by
    rw [fit_ok]; exact ⟨by rw [fits_iff]; norm_num [minI, maxI], rfl⟩
  simp [evalI, a64, hv, compute, h0, liftA]

/-! ## Missing features -/

def maybeMissing : Key → Option Contract := fun _ => some ⟨none, true⟩

theorem missing_flagged :
    (absI (topEnv maybeMissing) a64).checks = [⟨.missing, .possible⟩] := by
  decide

theorem missing_fails (ρ : Valuation) (h : ρ.int "a" = none) :
    evalI ρ a64 = .error (.missing "a") := by
  simp [evalI, a64, h]

end PolicyAlgebra.Examples
