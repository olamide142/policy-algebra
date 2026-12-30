import PolicyAlgebra.Expr

/-!
# M3 · The range analysis: abstract semantics

Model of `lib/analysis.ml` (`abs`, `assume`, `rat_op`, the checks, the
environment). Specification: `docs/analysis.md` §2–§5. Each definition
mirrors its OCaml counterpart, including the order in which checks are
emitted, so that the conformance tests can compare the two directly.
-/

namespace PolicyAlgebra

open Ival

/-- `Impossible | Possible | Certain` (the explanation strings are dropped). -/
inductive Status
  | impossible
  | possible
  | certain
  deriving DecidableEq, Repr

/-- One check of one node. -/
structure Check where
  kind : Kind
  status : Status
  deriving DecidableEq, Repr

/-- A feature's fact: its range and whether it may be missing. -/
structure Fact where
  range : Ival
  missing : Bool
  deriving DecidableEq, Repr

/-- Integer and Boolean features have separate identities. -/
inductive FTy
  | int
  | bool
  deriving DecidableEq, Repr

abbrev Key := String × FTy

/-- `env`: `none` is `Unreachable`; `some F` gives every feature's fact. -/
abbrev AEnv := Option (Key → Fact)

def lookup : AEnv → Key → Fact
  | none, _ => ⟨bot, false⟩
  | some F, k => F k

/-- `update`: an empty range makes the point unreachable only when the
feature cannot be missing either, so `update` is sound for every fact
(`inEnv_update` has no side condition). -/
def update : AEnv → Key → Fact → AEnv
  | none, _, _ => none
  | some F, k, x =>
    if x.range = bot ∧ x.missing = false then none else some (Function.update F k x)

def joinFact (x y : Fact) : Fact := ⟨join x.range y.range, x.missing || y.missing⟩

def joinEnv : AEnv → AEnv → AEnv
  | none, e => e
  | e, none => e
  | some F, some G => some fun k => joinFact (F k) (G k)

/-- Abstract Booleans: may it be true, may it be false. -/
structure BAbs where
  t : Bool
  f : Bool
  deriving DecidableEq, Repr

/-- Abstract rationals: the value hull, the numerator and the denominator. -/
structure QAbs where
  value : Ival
  num : Ival
  den : Ival
  deriving DecidableEq, Repr

/-- An abstract result: the value, the checks emitted (in order) and the
widest value seen (`None` if none). -/
structure Out (α : Type) where
  v : α
  checks : List Check
  width : Option ℕ

def maxW : Option ℕ → Option ℕ → Option ℕ
  | none, w => w
  | w, none => w
  | some a, some b => some (max a b)

def width2 (a b : Ival) : Option ℕ := maxW a.width b.width

/-- `emit`: checks of an unreachable node are `Impossible`. -/
def mask (E : AEnv) (cs : List Check) : List Check :=
  match E with
  | none => cs.map fun c => { c with status := .impossible }
  | some _ => cs

/-- Only reachable nodes count towards the width (`finish`). -/
def nodeW (E : AEnv) (w : Option ℕ) : Option ℕ :=
  match E with
  | none => none
  | some _ => w

/-! ## Checks -/

def overflowCheck (t : Ival) : Status :=
  if withinInt64 t then .impossible else if outsideInt64 t then .certain else .possible

def zeroCheck (d : Ival) : Status :=
  if ¬ containsZero d then .impossible else if isPointZero d then .certain else .possible

def fitsMag (i : Ival) : Bool :=
  match magnitude i with
  | none => true
  | some m => decide (m ≤ maxI)

def rationalCheck (n d : Ival) : Status :=
  if fitsMag n && fitsMag d then .impossible else .possible

def nonnegCheck (i : Ival) : Status :=
  match lower i with
  | none => .impossible
  | some lo =>
    if 0 ≤ lo then .impossible
    else
      match upper i with
      | some hi => if hi < 0 then .certain else .possible
      | none => .possible

/-! ## Comparisons -/

def cmpAbs (op : Cmp) (x y : Ival) : BAbs :=
  match x, y with
  | bot, _ => ⟨false, false⟩
  | _, bot => ⟨false, false⟩
  | I a b, I c d =>
    match op with
    | .lt => ⟨decide (a < d), decide (c ≤ b)⟩
    | .le => ⟨decide (a ≤ d), decide (c < b)⟩
    | .gt => ⟨decide (c < b), decide (a ≤ d)⟩
    | .ge => ⟨decide (c ≤ b), decide (a < d)⟩
    | .eq => ⟨decide (meet x y ≠ bot), !(decide (a = b) && decide (c = d) && decide (a = c))⟩

def negate : Cmp → Option Cmp
  | .lt => some .ge
  | .le => some .gt
  | .gt => some .le
  | .ge => some .lt
  | .eq => none

def flip : Cmp → Cmp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | .eq => .eq

/-- The values of `x` for which `x op y` can hold, for some `y` in `y`. -/
def boundFor (op : Cmp) (y : Ival) : Ival :=
  match y with
  | bot => bot
  | I c d =>
    match op with
    | .lt => atMost (d - 1)
    | .le => atMost d
    | .gt => atLeast (c + 1)
    | .ge => atLeast c
    | .eq => y

/-! ## Transfer functions -/

def arithAbs (op : Arith) (x y : Ival) : Ival × List Check :=
  match op with
  | .add => (add x y, [⟨.overflow, overflowCheck (add x y)⟩])
  | .sub => (sub x y, [⟨.overflow, overflowCheck (sub x y)⟩])
  | .mul => (mul x y, [⟨.overflow, overflowCheck (mul x y)⟩])
  | .min => (min_ x y, [])
  | .max => (max_ x y, [])
  | .divFloor => (div .floor x y, [⟨.divZero, zeroCheck y⟩, ⟨.overflow, overflowCheck (div .floor x y)⟩])
  | .divCeil => (div .ceil x y, [⟨.divZero, zeroCheck y⟩, ⟨.overflow, overflowCheck (div .ceil x y)⟩])

def qOfInt (i : Ival) : QAbs := ⟨i, i, if i = bot then bot else point 1⟩

def aroundZero : Ival → Ival
  | bot => bot
  | I lo hi => ofWide (min lo 0) (max hi 0)

def reducedNum (n : Ival) : Ival := clip (aroundZero n)

def reducedDen (d : Ival) : Ival :=
  match magnitude d with
  | none => bot
  | some m => clip (ofWide 1 m)

def symmetric (n : Ival) : Ival :=
  match magnitude n with
  | none => bot
  | some m => clip (ofWide (-m) m)

def qabsBot : QAbs := ⟨bot, bot, bot⟩

/-- `rat_op`: the result, the checks and the unreduced width. -/
def ratOp (op : RatOp) (x y : QAbs) : QAbs × List Check × Option ℕ :=
  if x.value = bot ∨ y.value = bot then (qabsBot, [], none)
  else
    match op with
    | .add =>
      let n := add (mul x.num y.den) (mul y.num x.den)
      let d := mul x.den y.den
      let num := reducedNum n
      (⟨meet (clip (add x.value y.value)) (aroundZero num), num, reducedDen d⟩,
        [⟨.overflow, rationalCheck n d⟩], width2 n d)
    | .sub =>
      let n := sub (mul x.num y.den) (mul y.num x.den)
      let d := mul x.den y.den
      let num := reducedNum n
      (⟨meet (clip (sub x.value y.value)) (aroundZero num), num, reducedDen d⟩,
        [⟨.overflow, rationalCheck n d⟩], width2 n d)
    | .mul =>
      let n := mul x.num y.num
      let d := mul x.den y.den
      let num := reducedNum n
      (⟨meet (clip (mul x.value y.value)) (aroundZero num), num, reducedDen d⟩,
        [⟨.overflow, rationalCheck n d⟩], width2 n d)
    | .div =>
      let zero : Check := ⟨.divZero, zeroCheck y.num⟩
      if isPointZero y.num then (qabsBot, [zero], none)
      else
        let n := mul x.num y.den
        let d := mul x.den y.num
        let num := symmetric n
        let byHull :=
          if containsZero y.value then int64
          else
            match lower (div .floor x.value y.value), upper (div .ceil x.value y.value) with
            | some lo, some hi => clip (ofWide lo hi)
            | _, _ => int64
        (⟨meet byHull (aroundZero num), num, reducedDen d⟩,
          [zero, ⟨.overflow, rationalCheck n d⟩], width2 n d)
    | .min => (⟨min_ x.value y.value, join x.num y.num, join x.den y.den⟩, [], none)
    | .max => (⟨max_ x.value y.value, join x.num y.num, join x.den y.den⟩, [], none)

/-- `refine_leaf`: narrow a feature operand. -/
def refineLeaf (E : AEnv) (e : IExpr) (bound : Ival) : AEnv :=
  match e with
  | .feat f =>
    let x := lookup E (f, .int)
    let range := meet x.range bound
    if range = x.range then E else update E (f, .int) { x with range := range }
  | _ => E

/-- `present`: features an evaluated expression read are present. -/
def present (E : AEnv) (fs : List String) : AEnv :=
  fs.foldl (fun E f =>
    let x := lookup E (f, .int)
    if x.missing then update E (f, .int) { x with missing := false } else E) E

mutual
/-- `abs` for integer expressions. -/
def absI (E : AEnv) : IExpr → Out Ival
  | .lit n =>
    let v := if E = none then bot else point n
    ⟨v, [], v.width⟩
  | .feat f =>
    let x := lookup E (f, .int)
    let v := clip x.range
    ⟨v, mask E [⟨.missing, if x.missing then .possible else .impossible⟩], nodeW E v.width⟩
  | .arith op l r =>
    let a := absI E l
    let b := absI E r
    let ex := arithAbs op a.v b.v
    let v := clip ex.1
    ⟨v, a.checks ++ b.checks ++ (if ex.2 = [] then [] else mask E ex.2),
      maxW (maxW a.width b.width)
        (maxW v.width (if ex.2 = [] then none else nodeW E (maxW v.width ex.1.width)))⟩
  | .uniform _ s bd =>
    let a := absI E s
    let b := absI E bd
    let v := match upper (meet b.v (atLeast 1)) with
      | some hi => ofWide 0 (hi - 1)
      | none => bot
    ⟨v, a.checks ++ b.checks ++ mask E [⟨.invalidBound, nonnegCheck (sub b.v (point 1))⟩],
      maxW (maxW a.width b.width) (nodeW E v.width)⟩
  | .round _ q =>
    let a := absQ E q
    ⟨a.v.value, a.checks, maxW a.width a.v.value.width⟩
  | .mulDiv r l m n =>
    let a := absI E l
    let b := absI E m
    let c := absI E n
    let p := mul a.v b.v
    let ex := div r p c.v
    let v := clip ex
    ⟨v, a.checks ++ b.checks ++ c.checks ++
        mask E [⟨.divZero, zeroCheck c.v⟩, ⟨.overflow, overflowCheck ex⟩],
      maxW (maxW (maxW a.width b.width) c.width)
        (nodeW E (maxW v.width (width2 p ex)))⟩

/-- `abs` for Boolean expressions. -/
def absB (E : AEnv) : BExpr → Out BAbs
  | .lit b => ⟨if E = none then ⟨false, false⟩ else ⟨b, !b⟩, [], none⟩
  | .feat f =>
    let x := lookup E (f, .bool)
    ⟨⟨decide (mem 1 x.range), decide (mem 0 x.range)⟩,
      mask E [⟨.missing, if x.missing then .possible else .impossible⟩], nodeW E (some 1)⟩
  | .cmp op l r =>
    let a := absI E l
    let b := absI E r
    ⟨cmpAbs op a.v b.v, a.checks ++ b.checks, maxW a.width b.width⟩
  | .and l r =>
    let a := absB E l
    let b := absB (assume E l true) r
    ⟨⟨a.v.t && b.v.t, a.v.f || (a.v.t && b.v.f)⟩, a.checks ++ b.checks, maxW a.width b.width⟩
  | .or l r =>
    let a := absB E l
    let b := absB (assume E l false) r
    ⟨⟨a.v.t || (a.v.f && b.v.t), a.v.f && b.v.f⟩, a.checks ++ b.checks, maxW a.width b.width⟩
  | .not l =>
    let a := absB E l
    ⟨⟨a.v.f, a.v.t⟩, a.checks, a.width⟩
  | .ratCmp op l r =>
    let a := absQ E l
    let b := absQ E r
    ⟨cmpAbs op a.v.value b.v.value, a.checks ++ b.checks,
      maxW (maxW a.width b.width) (width2 (mul a.v.num b.v.den) (mul b.v.num a.v.den))⟩

/-- `abs` for rational expressions. -/
def absQ (E : AEnv) : QExpr → Out QAbs
  | .ofInt l =>
    let a := absI E l
    ⟨qOfInt a.v, a.checks, a.width⟩
  | .arith op l r =>
    let a := absQ E l
    let b := absQ E r
    let q := ratOp op a.v b.v
    ⟨q.1, a.checks ++ b.checks ++ (if q.2.1 = [] then [] else mask E q.2.1),
      maxW (maxW a.width b.width)
        (maxW (maxW (width2 q.1.num q.1.den) q.2.2)
          (if q.2.1 = [] then none else nodeW E (maxW (width2 q.1.num q.1.den) q.2.2)))⟩

/-- `assume`: refine an environment by a Boolean expression's outcome. -/
def assume (E : AEnv) : BExpr → Bool → AEnv
  | .lit b, t => if E = none then none else if b = t then E else none
  | .not x, t => if E = none then none else assume E x (!t)
  | .and x y, t =>
    if E = none then none
    else if t then assume (assume E x true) y true
    else joinEnv (assume E x false) (assume (assume E x true) y false)
  | .or x y, t =>
    if E = none then none
    else if t then joinEnv (assume E x true) (assume (assume E x false) y true)
    else assume (assume E x false) y false
  | .feat f, t =>
    if E = none then none
    else
      let x := lookup E (f, .bool)
      update E (f, .bool) ⟨meet x.range (point (if t then 1 else 0)), false⟩
  | .cmp op l r, t =>
    if E = none then none
    else
      let E1 := present E (depsI l ++ depsI r)
      let x := (absI E1 l).v
      let y := (absI E1 r).v
      let b := cmpAbs op x y
      if (t && !b.t) || (!t && !b.f) then none
      else
        match (if t then some op else negate op) with
        | none => E1
        | some op' => refineLeaf (refineLeaf E1 l (boundFor op' y)) r (boundFor (flip op') x)
  | .ratCmp op l r, t =>
    if E = none then none
    else
      let E1 := present E (depsQ l ++ depsQ r)
      let b := cmpAbs op (absQ E1 l).v.value (absQ E1 r).v.value
      if (t && !b.t) || (!t && !b.f) then none else E1
end

/-! ## Contracts and admissible valuations -/

/-- A feature contract (`Contract.t`, the parts the analysis uses). -/
structure Contract where
  range : Option (ℤ × ℤ)
  mayBeMissing : Bool

/-- `of_contract`, and `unknown` when there is none. -/
def Contract.fact : Option Contract → Fact
  | none => ⟨int64, true⟩
  | some c => ⟨match c.range with
      | some (lo, hi) => ofWide lo hi
      | none => int64, c.mayBeMissing⟩

/-- `top_env` for a registry of contracts. -/
def topEnv (contracts : Key → Option Contract) : AEnv := some fun k => Contract.fact (contracts k)

/-- `γ` for one integer feature. -/
def FactOKI (x : Fact) : Option ℤ → Prop
  | none => x.missing = true
  | some v => Fits v ∧ mem v x.range

/-- `γ` for one Boolean feature. -/
def FactOKB (x : Fact) : Option Bool → Prop
  | none => x.missing = true
  | some b => mem (if b then 1 else 0) x.range

/-- `γ` for one feature, by its type. -/
def FactOK (ρ : Valuation) (k : Key) (x : Fact) : Prop :=
  match k.2 with
  | .int => FactOKI x (ρ.int k.1)
  | .bool => FactOKB x (ρ.bool k.1)

/-- `ρ ∈ γ(E)`. -/
def InEnv (ρ : Valuation) : AEnv → Prop
  | none => False
  | some F => ∀ k, FactOK ρ k (F k)

/-- `Adm(A)`: valuations that satisfy every contract. -/
def Admissible (contracts : Key → Option Contract) (ρ : Valuation) : Prop :=
  InEnv ρ (topEnv contracts)

def BAbs.Mem (b : Bool) (a : BAbs) : Prop := if b then a.t = true else a.f = true

def QAbs.Mem (q : ℚ) (a : QAbs) : Prop := memQ q a.value ∧ mem q.num a.num ∧ mem (q.den : ℤ) a.den

/-- A check that is not shown impossible, of a given kind, is among the
checks. -/
def Flagged (k : Kind) (cs : List Check) : Prop := ∃ c ∈ cs, c.kind = k ∧ c.status ≠ .impossible

end PolicyAlgebra
