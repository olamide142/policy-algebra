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
    | "feat" => return .feat (← str x)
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
  | .negCost => "negative_cost"
  | .negBudget => "negative_budget"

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


/-! ## Policies

A policy tree is read against its input type and yields its output type
(`Σ b, Pol a b`): the reader is a type checker for the JSON, so an ill-typed
tree is unreadable rather than silently cast. `reject` gets the verdict type
of its input, as the generator uses it. -/

deriving instance DecidableEq for Ty

def ids (xs : List Cand) : Json := Json.arr (xs.map fun c => Json.str c.id).toArray

def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray

def rkey (j : Json) : P RKey := do
  match ← arr j with
  | [d, e] =>
    let dir ← match ← str d with
      | "asc" => pure Dir.asc
      | "desc" => pure Dir.desc
      | s => throw s!"bad direction {s}"
    return ⟨dir, ← qexpr e⟩
  | _ => throw "bad key"

def agg (j : Json) : P Agg := do
  match ← arr j with
  | [t] => if (← str t) = "count" then pure .count else throw "bad aggregate"
  | [t, e] => if (← str t) = "sum" then return .sum (← iexpr e) else throw "bad aggregate"
  | [t, e, d] =>
    match ← str t with
    | "min_or" => return .minOr (← iexpr e) (← iexpr d)
    | "max_or" => return .maxOr (← iexpr e) (← iexpr d)
    | s => throw s!"bad aggregate {s}"
  | _ => throw "bad aggregate"

def members : (a : Ty) → String → P (Members a)
  | .set, "set" => pure .ofSet
  | .ranked, "ranked" => pure .ofRanked
  | .sel, "sel" => pure .ofSel
  | .alloc, "alloc" => pure .ofAlloc
  | .packing, "packing" => pure .ofPacking
  | _, m => throw s!"members {m} do not match the input type"

def res (j : Json) : P Res := do
  match ← arr j with
  | [n, d, l] => return ⟨← str n, ← iexpr d, ← iexpr l⟩
  | _ => throw "bad resource"

/-- The nodes whose input type is fixed, by equations on the input type so
that it is refined in each case. -/
def polAt : (a : Ty) → String → List Json → P ((b : Ty) × Pol a b)
  | .pair x _, "fst", [] => pure ⟨x, .fst⟩
  | .pair _ y, "snd", [] => pure ⟨y, .snd⟩
  | .set, "filter", [e] => do return ⟨.set, .filter (← bexpr e)⟩
  | .set, "rank", [ks] => do return ⟨.ranked, .rank (← (← arr ks).mapM rkey)⟩
  | .set, "best", [ks] => do return ⟨.sel, .best (← (← arr ks).mapM rkey)⟩
  | .ranked, "take", [k] => do return ⟨.sel, .take (← k.getInt?)⟩
  | .ranked, "greedy", [c, b] => do return ⟨.alloc, .greedy (← iexpr c) (← iexpr b)⟩
  | .ranked, "pack", [rs] => do return ⟨.packing, .pack (← (← arr rs).mapM res)⟩
  | .sel, "guard", [e] => do return ⟨.verdict .sel, .guard (← bexpr e)⟩
  | _, s, _ => throw s!"bad policy node {s}, or it does not apply to its input type"

partial def pol (a : Ty) (j : Json) : P ((b : Ty) × Pol a b) := do
  match ← arr j with
  | [] => throw "empty policy"
  | t :: rest =>
    match ← str t, rest with
    | "id", [] => return ⟨a, .id⟩
    | "seq", [p, q] =>
      let ⟨b, p⟩ ← pol a p
      let ⟨c, q⟩ ← pol b q
      return ⟨c, .seq p q⟩
    | "if", [c, p, q] =>
      let c ← bexpr c
      let ⟨b, p⟩ ← pol a p
      let ⟨b', q⟩ ← pol a q
      if h : b' = b then return ⟨b, .ite c p (h ▸ q)⟩ else throw "if: branch types differ"
    | "both", [p, q] =>
      let ⟨b, p⟩ ← pol a p
      let ⟨c, q⟩ ← pol a q
      return ⟨.pair b c, .both p q⟩
    | "accept", [] => return ⟨.verdict a, .accept⟩
    | "reject", [r] => return ⟨.verdict a, .reject (← str r)⟩
    | "compute", [e] => return ⟨.int, .compute (← iexpr e)⟩
    | "aggregate", [m, g] => return ⟨.int, .aggregate (← members a (← str m)) (← agg g)⟩
    | "require", [m, g, op, k] =>
      return ⟨.verdict a, .require (← members a (← str m)) (← agg g) (← cmp (← str op)) (← iexpr k)⟩
    | s, args => polAt a s args

def adecJ : String × ADec → Json
  | (id, .selected c) => Json.arr #[Json.str id, "selected", intJ c]
  | (id, .skipped c r) => Json.arr #[Json.str id, "skipped", intJ c, intJ r]

def pdecJ : String × PDec → Json
  | (id, .selected cs) => Json.arr #[Json.str id, "selected", Json.arr (cs.map intJ).toArray]
  | (id, .skipped cs bl) =>
    Json.arr #[Json.str id, "skipped", Json.arr (cs.map intJ).toArray, strs bl]

def reasonJ : Reason → String
  | .guard => "guard"
  | .require => "require"
  | .reject r => s!"reject:{r}"

/-- A policy's output, as the generator encodes it. -/
def outJ : (t : Ty) → t.denote → Json
  | .set, x => ids x
  | .ranked, x => ids x
  | .sel, x => ids x
  | .alloc, a => Json.mkObj [("budget", intJ a.budget), ("remaining", intJ a.remaining),
      ("selected", ids a.selected), ("decisions", Json.arr (a.decisions.map adecJ).toArray)]
  | .packing, p => Json.mkObj [("names", strs p.names),
      ("budgets", Json.arr (p.budgets.map intJ).toArray),
      ("remaining", Json.arr (p.remaining.map intJ).toArray), ("selected", ids p.selected),
      ("decisions", Json.arr (p.decisions.map pdecJ).toArray)]
  | .int, n => intJ n
  | .verdict t, .accepted y => Json.mkObj [("accepted", outJ t y)]
  | .verdict _, .rejected r vs => Json.mkObj [("rejected", Json.str (reasonJ r)), ("violations", strs vs)]
  | .pair a b, (y, z) => Json.arr #[outJ a y, outJ b z]

def perrJ : PErr → Json
  | .expr e => errJ e
  | .negBudget b => Json.mkObj [("err", Json.str s!"negative_budget:{b}")]
  | .negCost id c => Json.mkObj [("err", Json.str s!"negative_cost:{id}:{c}")]
  | .invalid n => Json.mkObj [("err", Json.str s!"invalid:{n}")]

def optInt (j : Json) : P (Option ℤ) := if j.isNull then pure none else some <$> int j

def optBool (j : Json) : P (Option Bool) := if j.isNull then pure none else some <$> j.getBool?

def runPolicy (c : Json) : P Json := do
  let ⟨b, p⟩ ← pol .set (← field c "policy")
  let sj ← field c "snapshot"
  let s ← optInt (← field sj "s")
  let g ← optBool (← field sj "g")
  let σ : Valuation := ⟨fun f => if f = "s" then s else none, fun f => if f = "g" then g else none,
    fun _ _ _ => 0⟩
  let xs ← (← arr (← field c "candidates")).mapM fun cj => do
    let id ← str (← field cj "id")
    let a ← optInt (← field cj "a")
    let bb ← optInt (← field cj "b")
    let f ← optBool (← field cj "f")
    let ρ : Valuation := ⟨fun n => if n = "a" then a else if n = "b" then bb else if n = "s" then s else none,
      fun n => if n = "f" then f else if n = "g" then g else none, fun _ _ _ => 0⟩
    return (⟨id, ρ⟩ : Cand)
  return match run σ p xs with
    | .ok v => Json.mkObj [("ok", outJ b v)]
    | .error e => perrJ e

/-! ## Stateful compositions, tables and events

Cells are register names and `t/<id>` for table entries, in a memory of
optional integers (a table entry may be absent). Each atom decides with a
filter whose candidates see their own feature `a` and the registers
(`reg:a`, …); it observes the retained identities, which are the keys
`set_each` writes. The snapshot `S` is every candidate's values, so an
event's candidates are looked up the same way. -/

abbrev SMem := String → Option ℤ

def slens : Lens SMem String (Option ℤ) :=
  ⟨fun m c => m c, fun m c v => fun c' => if c' = c then v else m c'⟩

def ssys : Sys SMem String String (Option ℤ) String (List String) :=
  ⟨slens, fun c => if c.startsWith "t/" then "t" else c, fun T k => T ++ "/" ++ k, id⟩

abbrev SS := List (String × Option ℤ)

/-- What an expression of a candidate (or of the context, `cand = none`)
sees. -/
def sval (m : SMem) (cand : Option (Option ℤ)) : Valuation where
  int f :=
    if f = "a" then cand.getD none
    else if f = "reg:a" then m "a" else if f = "reg:b" then m "b"
    else if f = "reg:c" then m "c" else none
  bool _ := none
  draw _ _ _ := 0

abbrev STr := Tr SS SMem (List String) Err String String (Option ℤ) String

partial def strans (j : Json) : P STr := do
  match ← arr j with
  | t :: rest =>
    match ← str t, rest with
    | "set", [r, e] =>
      let e ← iexpr e
      return .set (← str r) ⟨fun env => (evalI (sval env.m none) e).map some, .unbounded⟩
    | "set_each", [tb, e] =>
      let e ← iexpr e
      let f : String → Env SS SMem (List String) → Except Err (Option ℤ) := fun k env =>
        (evalI (sval env.m (some ((env.s.lookup k).getD none))) e).map some
      return .setEach (← str tb) .unbounded f
    | "when", [c, x] =>
      let c ← bexpr c
      return .when ⟨fun env => evalB (sval env.m none) c, .unbounded⟩ (← strans x)
    | "all", ts => return .all (← ts.mapM strans)
    | "seq", [x, y] => return .seq (← strans x) (← strans y)
    | s, _ => throw s!"bad transition node {s}"
  | [] => throw "empty transition"

/-- Decision types of a composition: a leaf decision is the retained ids. -/
inductive DT
  | leaf
  | pair (a b : DT)

@[reducible] def DT.denote : DT → Type
  | .leaf => List String
  | .pair a b => a.denote × b.denote

def DT.json : (d : DT) → d.denote → Json
  | .leaf, x => strs x
  | .pair a b, (x, y) => Json.arr #[a.json x, b.json y]

abbrev SC := Comp SS (List String) SMem String String (Option ℤ) String Err

/-- A composition as read, before it is built (the built one lives in
`Type 1`). -/
inductive CTree
  | atom (p : BExpr) (tr ev : STr)
  | par (x y : CTree)
  | seq (x y : CTree)

partial def ctree (j : Json) : P CTree := do
  match ← arr j with
  | [t, p, tr, ev] =>
    if (← str t) ≠ "atom" then throw "bad atom"
    return .atom (← bexpr p) (← strans tr) (← strans ev)
  | [t, x, y] =>
    match ← str t with
    | "par" => return .par (← ctree x) (← ctree y)
    | "seq" => return .seq (← ctree x) (← ctree y)
    | s => throw s!"bad composition node {s}"
  | _ => throw "bad composition"

def CTree.build : CTree → (d : DT) × SC d.denote
  | .atom p tr ev =>
    let decide : SS → SMem → Except Err (List String) := fun s m =>
      (filterC p (s.map fun (id, a) => (⟨id, sval m (some a)⟩ : Cand))).map (·.map Cand.id)
    ⟨.leaf, .atom ⟨⟨decide, .unbounded, id, tr⟩, ev⟩⟩
  | .par x y =>
    let ⟨a, x⟩ := x.build
    let ⟨b, y⟩ := y.build
    ⟨.pair a b, .par x y⟩
  | .seq x y =>
    let ⟨a, x⟩ := x.build
    let ⟨b, y⟩ := y.build
    ⟨.pair a b, .seq x y⟩

def smemJ (pool : List String) (m : SMem) : Json :=
  let o : Option ℤ → Json := fun v => match v with | none => Json.null | some n => intJ n
  Json.mkObj [("a", o (m "a")), ("b", o (m "b")), ("c", o (m "c")),
    ("t", Json.mkObj (pool.map fun id => (id, o (m ("t/" ++ id)))))]

def sterrJ : TErr Err String → Json
  | .eval e => errJ e
  | .conflict c => Json.mkObj [("err", Json.str s!"conflict:{c}")]

def runStateful (c : Json) : P (List (String × Json × Json)) := do
  let tj ← field c "tree"
  if tj.isNull then return []
  let built := (← ctree tj).build
  let d := built.1
  let A := built.2
  let cs ← (← arr (← field c "candidates")).mapM fun cj => do
    return (← str (← field cj "id"), ← optInt (← field cj "a"))
  let pool := cs.map Prod.fst
  let pick (k : String) : P SS := do
    let names ← (← arr (← field c k)).mapM str
    return cs.filter fun (id, _) => id ∈ names
  let dec ← pick "decide"
  let evs ← pick "events"
  let mj ← field c "memory"
  let tj ← field mj "t"
  let ra ← int (← field mj "a")
  let rb ← int (← field mj "b")
  let rc ← int (← field mj "c")
  let entries ← pool.mapM fun id => do return (id, ← optInt (← field tj id))
  let m0 : SMem := fun k =>
    if k = "a" then some ra else if k = "b" then some rb else if k = "c" then some rc
    else (entries.find? fun (id, _) => k = "t/" ++ id).bind Prod.snd
  let step := match stepC ssys A dec m0 with
    | .ok (y, δ) => Json.mkObj [("ok", Json.mkObj [("decision", d.json y),
        ("memory", smemJ pool (Delta.apply slens m0 δ))])]
    | .error e => sterrJ e
  let react := match reactC ssys A cs (evs.map Prod.fst) m0 with
    | .ok δ => Json.mkObj [("ok", smemJ pool (Delta.apply slens m0 δ))]
    | .error e => sterrJ e
  return [("step", ← field c "step", step), ("react", ← field c "react", react)]

/-! ## Random draws -/

def u64J (x : UInt64) : Json := intJ (if x.toNat < 2 ^ 63 then (x.toNat : ℤ) else x.toNat - 2 ^ 64)

def runUniform (c : Json) : P (List (String × Json × Json)) := do
  let seed ← int (← field c "seed")
  let stream ← str (← field c "stream")
  let cj ← field c "candidate"
  let cand ← if cj.isNull then pure none else some <$> str cj
  let bound ← int (← field c "bound")
  let got := match uniform seed stream cand bound with
    | none => Json.null
    | some v => intJ v
  return [("result", ← field c "result", got),
    ("hashes", ← field c "hashes", Json.arr #[u64J (fnv1a stream), u64J (splitmix64 (UInt64.ofInt seed))])]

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
  | "policy" => return [("result", ← field c "result", ← runPolicy c)]
  | "stateful" => runStateful c
  | "uniform" => runUniform c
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
