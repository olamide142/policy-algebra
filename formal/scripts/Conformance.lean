import PolicyAlgebra

/-!
# Conformance checker

Usage: `lake env lean --run scripts/Conformance.lean cases.json`
(or `make -C formal conformance SEED=… COUNT=…`, which also runs the OCaml
generator).

Reads the cases that `test/conformance/gen.exe` wrote by running the OCaml
implementation, recomputes each one with the Lean model's *definitions*, and
compares. It exits with status 1 and prints the first mismatches if any case
disagrees. See `docs/formal/conformance.md`.

This is a test, not a proof: it checks that the model's definitions compute
what the OCaml code computes on the generated inputs. The theorems are about
the model's definitions.
-/

open Lean PolicyAlgebra

namespace Conformance

abbrev P := Except String

def str (j : Json) : P String := j.getStr?

def int (j : Json) : P ℤ := do
  let s ← j.getStr?
  match s.toInt? with
  | some n => pure n
  | none => throw s!"not an integer: {s}"

def field (j : Json) (k : String) : P Json := j.getObjVal? k

def arr (j : Json) : P (List Json) := do
  let a ← j.getArr?
  pure a.toList

def arith : String → P Arith
  | "add" => pure .add
  | "sub" => pure .sub
  | "min" => pure .min
  | "max" => pure .max
  | "mul" => pure .mul
  | "div_floor" => pure .divFloor
  | "div_ceil" => pure .divCeil
  | s => throw s!"unknown operator {s}"

def ratOp : String → P RatOp
  | "add" => pure .add
  | "sub" => pure .sub
  | "mul" => pure .mul
  | "div" => pure .div
  | "min" => pure .min
  | "max" => pure .max
  | s => throw s!"unknown rational operator {s}"

def rounding : String → P Rounding
  | "floor" => pure .floor
  | "ceil" => pure .ceil
  | "half_even" => pure .halfEven
  | s => throw s!"unknown rounding {s}"

def cmp : String → P Cmp
  | "lt" => pure .lt
  | "le" => pure .le
  | "eq" => pure .eq
  | "ge" => pure .ge
  | "gt" => pure .gt
  | s => throw s!"unknown comparison {s}"

mutual
partial def iexpr (j : Json) : P IExpr := do
  match ← arr j with
  | [t, n] =>
    match ← str t with
    | "lit" => return .lit (← int n)
    | "feat" => return .feat (← str n)
    | s => throw s!"bad integer node {s}"
  | [t, r, q] =>
    match ← str t with
    | "round" => return .round (← rounding (← str r)) (← qexpr q)
    | s => throw s!"bad integer node {s}"
  | [t, op, a, b] =>
    match ← str t with
    | "arith" => return .arith (← arith (← str op)) (← iexpr a) (← iexpr b)
    | s => throw s!"bad integer node {s}"
  | [t, r, a, b, c] =>
    match ← str t with
    | "muldiv" => return .mulDiv (← rounding (← str r)) (← iexpr a) (← iexpr b) (← iexpr c)
    | s => throw s!"bad integer node {s}"
  | _ => throw s!"bad integer node {j.compress}"

partial def qexpr (j : Json) : P QExpr := do
  match ← arr j with
  | [t, a] =>
    match ← str t with
    | "of_int" => return .ofInt (← iexpr a)
    | s => throw s!"bad rational node {s}"
  | [t, op, a, b] =>
    match ← str t with
    | "arith" => return .arith (← ratOp (← str op)) (← qexpr a) (← qexpr b)
    | s => throw s!"bad rational node {s}"
  | _ => throw s!"bad rational node {j.compress}"

partial def bexpr (j : Json) : P BExpr := do
  match ← arr j with
  | [t, x] =>
    match ← str t with
    | "lit" => return .lit (← x.getBool?)
    | "not" => return .not (← bexpr x)
    | s => throw s!"bad Boolean node {s}"
  | [t, a, b] =>
    match ← str t with
    | "and" => return .and (← bexpr a) (← bexpr b)
    | "or" => return .or (← bexpr a) (← bexpr b)
    | s => throw s!"bad Boolean node {s}"
  | [t, op, a, b] =>
    match ← str t with
    | "cmp" => return .cmp (← cmp (← str op)) (← iexpr a) (← iexpr b)
    | "rat_cmp" => return .ratCmp (← cmp (← str op)) (← qexpr a) (← qexpr b)
    | s => throw s!"bad Boolean node {s}"
  | _ => throw s!"bad Boolean node {j.compress}"
end

/-! ## Rendering results the way the generator does -/

def intJ (n : ℤ) : Json := Json.str (toString n)
def ratJ (q : ℚ) : Json := Json.arr #[intJ q.num, intJ (q.den : ℤ)]

/-- OCaml names features `namespace.name`; the generator uses `conf`. -/
def errJ : Err → Json
  | .missing f => Json.mkObj [("err", Json.str s!"missing:conf.{f}")]
  | .overflow => Json.mkObj [("err", "overflow")]
  | .divZero => Json.mkObj [("err", "div_zero")]
  | .invalidBound => Json.mkObj [("err", "invalid_bound")]

def aerrJ : AErr → Json
  | .overflow => Json.mkObj [("err", "overflow")]
  | .divZero => Json.mkObj [("err", "div_zero")]

def resJ {α : Type} (f : α → Json) {ε : Type} (e : ε → Json) : Except ε α → Json
  | .ok v => Json.mkObj [("ok", f v)]
  | .error x => e x

def kindJ : Kind → String
  | .overflow => "overflow"
  | .divZero => "div_zero"
  | .missing => "missing"
  | .invalidBound => "invalid_bound"

def statusJ : Status → String
  | .impossible => "impossible"
  | .possible => "possible"
  | .certain => "certain"

def checksJ (cs : List Check) : Json :=
  Json.arr (cs.map fun c => Json.arr #[Json.str (kindJ c.kind), Json.str (statusJ c.status)]).toArray

def ivalJ : Ival → Json
  | .bot => "bot"
  | .I lo hi => Json.arr #[intJ lo, intJ hi]

def widthJ : Option ℕ → Json
  | none => Json.null
  | some w => Json.num (w : JsonNumber)

def analysisJ (checks : List Check) (result : Option Ival) (w : Option ℕ) : Json :=
  Json.mkObj [("checks", checksJ checks),
    ("result", match result with | none => Json.null | some i => ivalJ i),
    ("width", widthJ w)]

/-! ## Transitions over three registers

Memory is a function from register names to integers, with the lawful lens
of function update. Right-hand sides and conditions are expressions whose
features are the registers (`w` is a feature that is always missing), so a
reader is the model's own evaluator. -/

abbrev Mem := String → ℤ

def lens : Lens Mem String ℤ := ⟨fun m c => m c, fun m c v => fun c' => if c' = c then v else m c'⟩

def sys : Sys Mem String String ℤ Unit Unit := ⟨lens, id, fun T _ => T, fun _ => []⟩

abbrev T := Tr Unit Mem Unit Err String String ℤ Unit

def regs (m : Mem) : Valuation where
  int f := if f = "a" ∨ f = "b" ∨ f = "c" then some (m f) else none
  bool _ := none
  draw _ _ _ := 0

def rdI (e : IExpr) : Reader Unit Mem Unit Err ℤ String := ⟨fun env => evalI (regs env.m) e, .unbounded⟩

def rdB (e : BExpr) : Reader Unit Mem Unit Err Bool String := ⟨fun env => evalB (regs env.m) e, .unbounded⟩

partial def trans (j : Json) : P T := do
  match ← arr j with
  | t :: rest =>
    match ← str t, rest with
    | "set", [r, e] => return .set (← str r) (rdI (← iexpr e))
    | "when", [c, x] => return .when (rdB (← bexpr c)) (← trans x)
    | "all", ts => return .all (← ts.mapM trans)
    | "seq", [x, y] => return .seq (← trans x) (← trans y)
    | s, _ => throw s!"bad transition node {s}"
  | [] => throw "empty transition"

def memJ (m : Mem) : Json := Json.mkObj [("a", intJ (m "a")), ("b", intJ (m "b")), ("c", intJ (m "c"))]

def runTrans (c : Json) : P Json := do
  let t ← trans (← field c "trans")
  let mj ← field c "memory"
  let a ← int (← field mj "a")
  let b ← int (← field mj "b")
  let cc ← int (← field mj "c")
  let m0 : Mem := fun f => if f = "a" then a else if f = "b" then b else if f = "c" then cc else 0
  return match delta sys t ⟨(), m0, ()⟩ with
    | .ok d => Json.mkObj [("ok", memJ (Delta.apply lens m0 d))]
    | .error (.eval e) => errJ e
    | .error (.conflict r) => Json.mkObj [("err", Json.str s!"conflict:{r}")]

/-! ## Recomputing each case -/

structure FactIn where
  lo : ℤ
  hi : ℤ
  missing : Bool
  value : Option ℤ

def factIn (j : Json) : P FactIn := do
  let v ← field j "value"
  return ⟨← int (← field j "lo"), ← int (← field j "hi"), ← (← field j "missing").getBool?,
    ← if v.isNull then pure none else some <$> int v⟩

/-- The analysis environment: the two facts, every other feature unknown. -/
def env (a b : FactIn) : AEnv :=
  some fun k =>
    if k = ("a", .int) then Contract.fact (some ⟨some (a.lo, a.hi), a.missing⟩)
    else if k = ("b", .int) then Contract.fact (some ⟨some (b.lo, b.hi), b.missing⟩)
    else Contract.fact none

def valuation (a b : FactIn) : Valuation where
  int f := if f = "a" then a.value else if f = "b" then b.value else none
  bool _ := none
  draw _ _ _ := 0

/-- The expected and the recomputed result, for each case. -/
def recompute (c : Json) : P (List (String × Json × Json)) := do
  match ← str (← field c "kind") with
  | "arith" =>
    let r := compute (← arith (← str (← field c "op"))) (← int (← field c "x")) (← int (← field c "y"))
    return [("result", ← field c "result", resJ intJ aerrJ r)]
  | "muldiv" =>
    let r := mulDiv (← rounding (← str (← field c "rounding"))) (← int (← field c "x"))
      (← int (← field c "y")) (← int (← field c "z"))
    return [("result", ← field c "result", resJ intJ aerrJ r)]
  | "rat" =>
    let q (j : Json) : P ℚ := do
      match ← arr j with
      | [n, d] => return (← int n : ℚ) / (← int d : ℚ)
      | _ => throw "bad rational"
    let x ← q (← field c "x")
    let y ← q (← field c "y")
    let op ← ratOp (← str (← field c "op"))
    let cmpJ : Json := Json.num (if x < y then (-1 : Int) else if x = y then 0 else 1)
    return [("result", ← field c "result", resJ ratJ aerrJ (computeQ op x y)),
      ("compare", ← field c "compare", cmpJ),
      ("inputs", Json.arr #[← field c "x", ← field c "y"], Json.arr #[ratJ x, ratJ y])]
  | "round" =>
    let j ← field c "q"
    let q ← match ← arr j with
      | [n, d] => pure ((← int n : ℚ) / (← int d : ℚ))
      | _ => throw "bad rational"
    let got := Json.mkObj [("floor", intJ (roundQ .floor q)), ("ceil", intJ (roundQ .ceil q)),
      ("half_even", intJ (roundQ .halfEven q))]
    return [("results", ← field c "results", got)]
  | "expr" =>
    let a ← factIn (← field c "a")
    let b ← factIn (← field c "b")
    let E := env a b
    let ρ := valuation a b
    let e ← field c "expr"
    match ← str (← field c "type") with
    | "int" =>
      let x ← iexpr e
      let o := absI E x
      return [("eval", ← field c "eval", resJ intJ errJ (evalI ρ x)),
        ("analysis", ← field c "analysis", analysisJ o.checks (some o.v) o.width)]
    | "bool" =>
      let x ← bexpr e
      let o := absB E x
      return [("eval", ← field c "eval", resJ Json.bool errJ (evalB ρ x)),
        ("analysis", ← field c "analysis", analysisJ o.checks none o.width)]
    | "rat" =>
      let x ← qexpr e
      let o := absQ E x
      return [("eval", ← field c "eval", resJ ratJ errJ (evalQ ρ x)),
        ("analysis", ← field c "analysis", analysisJ o.checks (some o.v.value) o.width)]
    | s => throw s!"unknown expression type {s}"
  | "trans" => return [("result", ← field c "result", ← runTrans c)]
  | s => throw s!"unknown case kind {s}"

end Conformance

open Conformance in
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: Conformance.lean cases.json"; return 2
  let text ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse text)
  let cases ← IO.ofExcept (j.getObjValAs? (Array Json) "cases")
  let seed := (j.getObjValD "seed").compress
  let mut failures := 0
  let mut errors := 0
  let mut kinds : Std.HashMap String Nat := {}
  for c in cases do
    let kind := ((c.getObjValD "kind").getStr?).toOption.getD "?"
    kinds := kinds.insert kind (kinds.getD kind 0 + 1)
    match recompute c with
    | .error msg =>
      errors := errors + 1
      if errors ≤ 5 then IO.eprintln s!"cannot read case: {msg}\n  {c.compress}"
    | .ok parts =>
      for (name, want, got) in parts do
        if want != got then
          failures := failures + 1
          if failures ≤ 10 then
            IO.eprintln s!"MISMATCH ({name}) in {c.compress}\n  OCaml: {want.compress}\n  Lean:  {got.compress}"
  let summary := ", ".intercalate (kinds.toList.map fun (k, n) => s!"{k} {n}")
  IO.println s!"seed {seed}: {cases.size} cases ({summary}); {failures} mismatches, {errors} unreadable"
  return if failures = 0 ∧ errors = 0 then 0 else 1
