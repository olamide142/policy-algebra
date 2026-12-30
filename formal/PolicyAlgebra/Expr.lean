import PolicyAlgebra.Interval

/-!
# M3 · Expressions and their concrete semantics

Model of `lib/expr.ml` (`Expr.t`, `eval_in`, `eval_with`). Specification:
`docs/analysis.md` §1 and `docs/semantics.md`.

The OCaml GADT `('s, 'c, 'a) Expr.t` is split by result type into three
mutually inductive types: `IExpr` (int64), `BExpr` (bool) and `QExpr`
(rational). Correspondence (`docs/formal/correspondence.md`):

| OCaml | Lean |
|---|---|
| `Int n` | `IExpr.lit n` |
| `Bool b` | `BExpr.lit b` |
| `Field f`, `Snapshot f` (int / bool) | `IExpr.feat`, `BExpr.feat` (by identity) |
| `Ctx e` | `e` (scoping does not change values) |
| `Arith`, `Cmp`, `And`, `Or`, `Not` | `arith`, `cmp`, `and`, `or`, `not` |
| `Uniform {seed; stream; bound}` | `uniform stream seed bound`, with the draw abstract |
| `Of_int`, `Rat_arith`, `Rat_cmp`, `Round`, `Mul_div` | `ofInt`, `QExpr.arith`, `ratCmp`, `round`, `mulDiv` |

Error messages carry the failing expression's text in OCaml; the model keeps
the error's kind (and the feature, for a missing value).
-/

namespace PolicyAlgebra

/-- `Lt | Le | Eq | Ge | Gt`. -/
inductive Cmp
  | lt
  | le
  | eq
  | ge
  | gt
  deriving DecidableEq, Repr

/-- `Expr.compare_with` / `Expr.holds`. -/
def Cmp.eval {α : Type} [LinearOrder α] : Cmp → α → α → Bool
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .eq, x, y => decide (x = y)
  | .ge, x, y => decide (x ≥ y)
  | .gt, x, y => decide (x > y)

theorem Cmp.eval_cast (op : Cmp) (x y : ℤ) : op.eval (x : ℚ) (y : ℚ) = op.eval x y := by
  cases op <;> simp [Cmp.eval]

mutual
/-- Integer expressions. -/
inductive IExpr
  | lit (n : ℤ)
  | feat (f : String)
  | arith (op : Arith) (a b : IExpr)
  | uniform (stream : String) (seed bound : IExpr)
  | round (r : Rounding) (q : QExpr)
  | mulDiv (r : Rounding) (a b c : IExpr)

/-- Boolean expressions. -/
inductive BExpr
  | lit (b : Bool)
  | feat (f : String)
  | cmp (op : Cmp) (a b : IExpr)
  | and (a b : BExpr)
  | or (a b : BExpr)
  | not (a : BExpr)
  | ratCmp (op : Cmp) (a b : QExpr)

/-- Rational expressions. -/
inductive QExpr
  | ofInt (a : IExpr)
  | arith (op : RatOp) (a b : QExpr)
end

/-- The kinds of evaluation failure (`Analysis.failure`). Expressions raise
the first four; `negCost` and `negBudget` are raised by packing (M4). -/
inductive Kind
  | overflow
  | divZero
  | missing
  | invalidBound
  | negCost
  | negBudget
  deriving DecidableEq, Repr

/-- Evaluation errors (`Error.t`, restricted to expressions). -/
inductive Err
  | missing (f : String)
  | overflow
  | divZero
  | invalidBound
  deriving DecidableEq, Repr

def Err.kind : Err → Kind
  | .missing _ => .missing
  | .overflow => .overflow
  | .divZero => .divZero
  | .invalidBound => .invalidBound

def liftA {α : Type} : Except AErr α → Except Err α
  | .ok v => .ok v
  | .error .overflow => .error .overflow
  | .error .divZero => .error .divZero

/-- A valuation (`Expr.lookup` over an assignment): each feature's value, or
missing. Integer and Boolean features are separate (OCaml features are
typed). `draw seed stream bound` is the random draw, left abstract
(`Value.uniform`, specified bit-exactly in ADR 0011). -/
structure Valuation where
  int : String → Option ℤ
  bool : String → Option Bool
  draw : ℤ → String → ℤ → ℤ

/-- The draw's contract: in `[0, bound)` for a positive bound. -/
def Valuation.DrawOK (ρ : Valuation) : Prop :=
  ∀ s st b, 0 < b → 0 ≤ ρ.draw s st b ∧ ρ.draw s st b < b

mutual
/-- `Expr.eval_with` for integer expressions: operands left to right, the
first error is the result. -/
def evalI (ρ : Valuation) : IExpr → Except Err ℤ
  | .lit n => .ok n
  | .feat f =>
      match ρ.int f with
      | some v => .ok v
      | none => .error (.missing f)
  | .arith op a b =>
      match evalI ρ a with
      | .error e => .error e
      | .ok x =>
        match evalI ρ b with
        | .error e => .error e
        | .ok y => liftA (compute op x y)
  | .uniform st s b =>
      match evalI ρ s with
      | .error e => .error e
      | .ok sv =>
        match evalI ρ b with
        | .error e => .error e
        | .ok bv => if bv ≤ 0 then .error .invalidBound else .ok (ρ.draw sv st bv)
  | .round r q =>
      match evalQ ρ q with
      | .error e => .error e
      | .ok x => .ok (roundQ r x)
  | .mulDiv r a b c =>
      match evalI ρ a with
      | .error e => .error e
      | .ok x =>
        match evalI ρ b with
        | .error e => .error e
        | .ok y =>
          match evalI ρ c with
          | .error e => .error e
          | .ok z => liftA (mulDiv r x y z)

/-- `Expr.eval_with` for Boolean expressions; `and_` and `or_` short-circuit. -/
def evalB (ρ : Valuation) : BExpr → Except Err Bool
  | .lit b => .ok b
  | .feat f =>
      match ρ.bool f with
      | some v => .ok v
      | none => .error (.missing f)
  | .cmp op a b =>
      match evalI ρ a with
      | .error e => .error e
      | .ok x =>
        match evalI ρ b with
        | .error e => .error e
        | .ok y => .ok (op.eval x y)
  | .and a b =>
      match evalB ρ a with
      | .error e => .error e
      | .ok false => .ok false
      | .ok true => evalB ρ b
  | .or a b =>
      match evalB ρ a with
      | .error e => .error e
      | .ok true => .ok true
      | .ok false => evalB ρ b
  | .not a =>
      match evalB ρ a with
      | .error e => .error e
      | .ok v => .ok (!v)
  | .ratCmp op a b =>
      match evalQ ρ a with
      | .error e => .error e
      | .ok x =>
        match evalQ ρ b with
        | .error e => .error e
        | .ok y => .ok (op.eval x y)

/-- `Expr.eval_with` for rational expressions. -/
def evalQ (ρ : Valuation) : QExpr → Except Err ℚ
  | .ofInt a =>
      match evalI ρ a with
      | .error e => .error e
      | .ok x => .ok (x : ℚ)
  | .arith op a b =>
      match evalQ ρ a with
      | .error e => .error e
      | .ok x =>
        match evalQ ρ b with
        | .error e => .error e
        | .ok y => liftA (computeQ op x y)
end

mutual
/-- Literals are 64-bit (`Expr.int : int64 -> _`). -/
def WFI : IExpr → Prop
  | .lit n => Fits n
  | .feat _ => True
  | .arith _ a b => WFI a ∧ WFI b
  | .uniform _ s b => WFI s ∧ WFI b
  | .round _ q => WFQ q
  | .mulDiv _ a b c => WFI a ∧ WFI b ∧ WFI c

def WFB : BExpr → Prop
  | .lit _ => True
  | .feat _ => True
  | .cmp _ a b => WFI a ∧ WFI b
  | .and a b => WFB a ∧ WFB b
  | .or a b => WFB a ∧ WFB b
  | .not a => WFB a
  | .ratCmp _ a b => WFQ a ∧ WFQ b

def WFQ : QExpr → Prop
  | .ofInt a => WFI a
  | .arith _ a b => WFQ a ∧ WFQ b
end

mutual
/-- The integer features an expression reads (`Expr.dependencies`). -/
def depsI : IExpr → List String
  | .lit _ => []
  | .feat f => [f]
  | .arith _ a b => depsI a ++ depsI b
  | .uniform _ s b => depsI s ++ depsI b
  | .round _ q => depsQ q
  | .mulDiv _ a b c => depsI a ++ depsI b ++ depsI c

def depsQ : QExpr → List String
  | .ofInt a => depsI a
  | .arith _ a b => depsQ a ++ depsQ b
end

end PolicyAlgebra
