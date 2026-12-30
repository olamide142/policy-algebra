import PolicyAlgebra.Expr
import Mathlib.Data.List.Lex
import Mathlib.Data.String.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# M4 · Typed policies and their executable semantics

Model of `lib/policy.mli` (syntax), `lib/eval.ml` (`go`), and the collection
modules `lib/candidate_set.ml`, `lib/ranked.ml`, `lib/selection.ml`,
`lib/allocation.ml`, `lib/packing.ml`, `lib/verdict.ml`. Specification:
`docs/semantics.md`.

**Types.** The OCaml GADT `('s, 'a, 'b) Policy.t` is indexed by OCaml types.
Here it is an inductive family `Pol : Ty → Ty → Type` over a small universe
`Ty` of the collection types the library has, with `Ty.denote` giving each
its Lean type. An ill-shaped composition such as `take 1 >>> rank ks` does
not type-check here either.

**Candidates.** A candidate is its identity and its valuation (`Cand.ρ`):
the values of the features a candidate expression reads, the snapshot's
included. Context expressions (`Expr.ctx`: budgets, `compute`, `if_`
conditions, `min_of` defaults, `require` thresholds) are evaluated under the
snapshot's valuation `σ`. That a context expression has the same value under
a candidate's valuation is a hypothesis where it is needed (S3), justified in
OCaml by the abstract `scope` type.

**Order of evaluation.** Every definition follows the OCaml evaluation order,
so the first error is the same (`docs/semantics.md`). Two are restated:
* `best` evaluates every candidate's keys first and then scans. OCaml
  interleaves the two; the scan cannot fail and evaluation is pure in the
  model, so the result and the first error are the same.
* `rank` sorts with `List.mergeSort` (stable). OCaml uses `List.stable_sort`.
  With distinct identities the comparison is a strict total order and the
  sorted list is unique (`rank_unique`), so the algorithm does not matter.

Error messages are not modelled; errors keep their kind and the data the
conformance tests compare.
-/

namespace PolicyAlgebra

/-- A candidate: its identity and its features. -/
structure Cand where
  id : String
  ρ : Valuation

inductive Dir
  | asc
  | desc
  deriving DecidableEq, Repr

/-- A rank key (`Policy.key`): a rational expression and a direction. -/
structure RKey where
  dir : Dir
  e : QExpr

/-- `Desc` compares with the arguments swapped (`Ranked.compare_keys`). Over
`ℚ` that is comparing negated values; there is no overflow to avoid. -/
def Dir.apply : Dir → ℚ → ℚ
  | .asc, q => q
  | .desc, q => -q

/-- One resource of a multi-resource packing (`Policy.resource`). -/
structure Res where
  name : String
  demand : IExpr
  limit : IExpr

/-- `Policy.aggregate`. -/
inductive Agg
  | count
  | sum (e : IExpr)
  | minOr (e d : IExpr)
  | maxOr (e d : IExpr)

/-- `Allocation.decision`. -/
inductive ADec
  | selected (cost : ℤ)
  | skipped (cost remaining : ℤ)
  deriving DecidableEq, Repr

/-- `Allocation.t`. `used` is derived, as in OCaml. -/
structure Alloc where
  budget : ℤ
  remaining : ℤ
  selected : List Cand
  decisions : List (String × ADec)

def Alloc.used (a : Alloc) : ℤ := a.budget - a.remaining

/-- `Packing.decision`. -/
inductive PDec
  | selected (costs : List ℤ)
  | skipped (costs : List ℤ) (blocking : List String)
  deriving DecidableEq, Repr

/-- `Packing.t`. -/
structure Packing where
  names : List String
  budgets : List ℤ
  remaining : List ℤ
  selected : List Cand
  decisions : List (String × PDec)

/-- Why a verdict rejects. OCaml keeps a printed reason; the model keeps
which construct rejected, and `reject`'s own reason. -/
inductive Reason
  | guard
  | reject (r : String)
  | require
  deriving DecidableEq, Repr

/-- `Verdict.t`. A rejection is a successful evaluation. -/
inductive Verdict (α : Type)
  | accepted (a : α)
  | rejected (reason : Reason) (violations : List String)

/-- The collection types (indices of `Policy.t`). -/
inductive Ty
  | set
  | ranked
  | sel
  | alloc
  | packing
  | int
  | verdict (t : Ty)
  | pair (a b : Ty)

/-- The Lean type of each index. Sets, rankings and selections are lists of
candidates; which list is which is fixed by the index, as in OCaml, where
the three abstract types share a representation. -/
@[reducible] def Ty.denote : Ty → Type
  | .set => List Cand
  | .ranked => List Cand
  | .sel => List Cand
  | .alloc => Alloc
  | .packing => Packing
  | .int => ℤ
  | .verdict t => Verdict t.denote
  | .pair a b => a.denote × b.denote

/-- `Policy.members`: which candidates an aggregate ranges over. -/
inductive Members : Ty → Type
  | ofSet : Members .set
  | ofRanked : Members .ranked
  | ofSel : Members .sel
  | ofAlloc : Members .alloc
  | ofPacking : Members .packing

def Members.get : {a : Ty} → Members a → a.denote → List Cand
  | _, .ofSet, x => x
  | _, .ofRanked, x => x
  | _, .ofSel, x => x
  | _, .ofAlloc, x => x.selected
  | _, .ofPacking, x => x.selected

/-- Policy syntax (`Policy.t`). -/
inductive Pol : Ty → Ty → Type
  | id {a : Ty} : Pol a a
  | seq {a b c : Ty} (p : Pol a b) (q : Pol b c) : Pol a c
  | filter (p : BExpr) : Pol .set .set
  | rank (ks : List RKey) : Pol .set .ranked
  | take (k : ℤ) : Pol .ranked .sel
  | best (ks : List RKey) : Pol .set .sel
  | greedy (cost budget : IExpr) : Pol .ranked .alloc
  | pack (rs : List Res) : Pol .ranked .packing
  | ite {a b : Ty} (c : BExpr) (p q : Pol a b) : Pol a b
  | both {a b c : Ty} (p : Pol a b) (q : Pol a c) : Pol a (.pair b c)
  | fst {a b : Ty} : Pol (.pair a b) a
  | snd {a b : Ty} : Pol (.pair a b) b
  | guard (p : BExpr) : Pol .sel (.verdict .sel)
  | accept {a : Ty} : Pol a (.verdict a)
  | reject {a b : Ty} (r : String) : Pol a (.verdict b)
  | compute {a : Ty} (e : IExpr) : Pol a .int
  | aggregate {a : Ty} (m : Members a) (g : Agg) : Pol a .int
  | require {a : Ty} (m : Members a) (g : Agg) (op : Cmp) (k : IExpr) : Pol a (.verdict a)

/-- Policy errors (`Error.t`, the constructors evaluation can raise). -/
inductive PErr
  | expr (e : Err)
  | negBudget (b : ℤ)
  | negCost (id : String) (c : ℤ)
  | invalid (node : String)

/-! ## Primitives -/

def liftP {α : Type} : Except Err α → Except PErr α
  | .ok v => .ok v
  | .error e => .error (.expr e)

/-- `Candidate_set.filter`: order-preserving, first error. -/
def filterC (p : BExpr) : List Cand → Except Err (List Cand)
  | [] => .ok []
  | x :: xs =>
    match evalB x.ρ p with
    | .error e => .error e
    | .ok b =>
      match filterC p xs with
      | .error e => .error e
      | .ok ys => .ok (if b then x :: ys else ys)

/-- `Eval.eval_keys`: one candidate's keys, left to right. -/
def evalKeys (x : Cand) : List RKey → Except Err (List ℚ)
  | [] => .ok []
  | k :: ks =>
    match evalQ x.ρ k.e with
    | .error e => .error e
    | .ok v =>
      match evalKeys x ks with
      | .error e => .error e
      | .ok vs => .ok (k.dir.apply v :: vs)

/-- Every candidate's keys, in set order (`Ranked.rank`'s first phase). -/
def keyed (ks : List RKey) : List Cand → Except Err (List (List ℚ × Cand))
  | [] => .ok []
  | x :: xs =>
    match evalKeys x ks with
    | .error e => .error e
    | .ok k =>
      match keyed ks xs with
      | .error e => .error e
      | .ok r => .ok ((k, x) :: r)

/-- The total order of a ranking (`Ranked.compare_keyed`): keys
lexicographically, then identity ascending. -/
abbrev RK := Lex (List ℚ × String)

def rk (p : List ℚ × Cand) : RK := toLex (p.1, p.2.id)

def rkLe (a b : List ℚ × Cand) : Bool := decide (rk a ≤ rk b)

/-- `Ranked.rank`. -/
def rankC (ks : List RKey) (xs : List Cand) : Except Err (List Cand) :=
  match keyed ks xs with
  | .error e => .error e
  | .ok l => .ok ((l.mergeSort rkLe).map Prod.snd)

/-- `Ranked.best`'s scan: keep the incumbent when it compares `≤`. -/
def bestScan : Option (List ℚ × Cand) → List (List ℚ × Cand) → Option (List ℚ × Cand)
  | cur, [] => cur
  | none, p :: ps => bestScan (some p) ps
  | some c, p :: ps => bestScan (if rk c ≤ rk p then some c else some p) ps

/-- `Selection.best`. -/
def bestC (ks : List RKey) (xs : List Cand) : Except Err (List Cand) :=
  match keyed ks xs with
  | .error e => .error e
  | .ok l => .ok ((bestScan none l).map Prod.snd).toList

/-- `Selection.take`. -/
def takeC (k : ℤ) (xs : List Cand) : Except PErr (List Cand) :=
  if k < 0 then .error (.invalid "take") else .ok (xs.take k.toNat)

/-- `Allocation.greedy_pack`'s scan: `(remaining, selected, decisions)`. -/
def greedyScan (cost : IExpr) : ℤ → List Cand → Except PErr (ℤ × List Cand × List (String × ADec))
  | rem, [] => .ok (rem, [], [])
  | rem, x :: xs =>
    match evalI x.ρ cost with
    | .error e => .error (.expr e)
    | .ok c =>
      if c < 0 then .error (.negCost x.id c)
      else if c ≤ rem then
        match greedyScan cost (rem - c) xs with
        | .error e => .error e
        | .ok (r, s, d) => .ok (r, x :: s, (x.id, .selected c) :: d)
      else
        match greedyScan cost rem xs with
        | .error e => .error e
        | .ok (r, s, d) => .ok (r, s, (x.id, .skipped c rem) :: d)

/-- `Greedy_pack`: the budget (a context expression) once, then the scan. -/
def greedyC (σ : Valuation) (cost budget : IExpr) (xs : List Cand) : Except PErr Alloc :=
  match evalI σ budget with
  | .error e => .error (.expr e)
  | .ok b =>
    if b < 0 then .error (.negBudget b)
    else
      match greedyScan cost b xs with
      | .error e => .error e
      | .ok (r, s, d) => .ok ⟨b, r, s, d⟩

/-- One candidate's costs, in resource order. -/
def evalCosts (x : Cand) : List Res → Except Err (List ℤ)
  | [] => .ok []
  | r :: rs =>
    match evalI x.ρ r.demand with
    | .error e => .error e
    | .ok c =>
      match evalCosts x rs with
      | .error e => .error e
      | .ok cs => .ok (c :: cs)

/-- The budgets, in resource order. -/
def evalLimits (σ : Valuation) : List Res → Except Err (List ℤ)
  | [] => .ok []
  | r :: rs =>
    match evalI σ r.limit with
    | .error e => .error e
    | .ok b =>
      match evalLimits σ rs with
      | .error e => .error e
      | .ok bs => .ok (b :: bs)

/-- The resources a candidate does not fit, in resource order. -/
def blockingOf : List String → List ℤ → List ℤ → List String
  | n :: ns, c :: cs, r :: rs => if r < c then n :: blockingOf ns cs rs else blockingOf ns cs rs
  | _, _, _ => []

/-- `Packing.pack`'s scan. -/
def packScan (names : List String) (rs : List Res) :
    List ℤ → List Cand → Except PErr (List ℤ × List Cand × List (String × PDec))
  | rem, [] => .ok (rem, [], [])
  | rem, x :: xs =>
    match evalCosts x rs with
    | .error e => .error (.expr e)
    | .ok cs =>
      match cs.find? (· < 0) with
      | some c => .error (.negCost x.id c)
      | none =>
        if blockingOf names cs rem = [] then
          match packScan names rs (List.zipWith (· - ·) rem cs) xs with
          | .error e => .error e
          | .ok (r, s, d) => .ok (r, x :: s, (x.id, .selected cs) :: d)
        else
          match packScan names rs rem xs with
          | .error e => .error e
          | .ok (r, s, d) => .ok (r, s, (x.id, .skipped cs (blockingOf names cs rem)) :: d)

/-- `Pack`: every budget first, then `Packing.pack`'s validation, then the scan. -/
def packC (σ : Valuation) (rs : List Res) (xs : List Cand) : Except PErr Packing :=
  match evalLimits σ rs with
  | .error e => .error (.expr e)
  | .ok bs =>
    let names := rs.map Res.name
    if names = [] then .error (.invalid "pack")
    else if ¬ names.Nodup then .error (.invalid "pack")
    else
      match bs.find? (· < 0) with
      | some b => .error (.negBudget b)
      | none =>
        match packScan names rs bs xs with
        | .error e => .error e
        | .ok (r, s, d) => .ok ⟨names, bs, r, s, d⟩

/-- `guard`'s violations, in order, stopping at the first error. -/
def violations (p : BExpr) : List Cand → Except Err (List String)
  | [] => .ok []
  | x :: xs =>
    match evalB x.ρ p with
    | .error e => .error e
    | .ok b =>
      match violations p xs with
      | .error e => .error e
      | .ok vs => .ok (if b then vs else x.id :: vs)

/-- A checked sum, left to right (`Eval.aggregate`, `Sum`). -/
def sumC (e : IExpr) : ℤ → List Cand → Except PErr ℤ
  | acc, [] => .ok acc
  | acc, x :: xs =>
    match evalI x.ρ e with
    | .error er => .error (.expr er)
    | .ok v => if Fits (acc + v) then sumC e (acc + v) xs else .error (.expr .overflow)

/-- The least or greatest value after the first (`Eval.aggregate`, `extreme`). -/
def foldExt (pick : ℤ → ℤ → ℤ) (e : IExpr) : ℤ → List Cand → Except PErr ℤ
  | acc, [] => .ok acc
  | acc, x :: xs =>
    match evalI x.ρ e with
    | .error er => .error (.expr er)
    | .ok v => foldExt pick e (pick v acc) xs

def extremeC (pick : ℤ → ℤ → ℤ) (σ : Valuation) (e d : IExpr) : List Cand → Except PErr ℤ
  | [] => liftP (evalI σ d)
  | x :: xs =>
    match evalI x.ρ e with
    | .error er => .error (.expr er)
    | .ok v => foldExt pick e v xs

/-- `Eval.aggregate`. -/
def aggC (σ : Valuation) : Agg → List Cand → Except PErr ℤ
  | .count, xs => .ok xs.length
  | .sum e, xs => sumC e 0 xs
  | .minOr e d, xs => extremeC min σ e d xs
  | .maxOr e d, xs => extremeC max σ e d xs

/-! ## The interpreter -/

/-- `Eval.go`: evaluate a policy on an input under snapshot valuation `σ`. -/
def run (σ : Valuation) : {a b : Ty} → Pol a b → a.denote → Except PErr b.denote
  | _, _, .id, x => .ok x
  | _, _, .seq p q, x =>
    match run σ p x with
    | .error e => .error e
    | .ok y => run σ q y
  | _, _, .filter p, x => liftP (filterC p x)
  | _, _, .rank ks, x => liftP (rankC ks x)
  | _, _, .take k, x => takeC k x
  | _, _, .best ks, x => liftP (bestC ks x)
  | _, _, .greedy c b, x => greedyC σ c b x
  | _, _, .pack rs, x => packC σ rs x
  | _, _, .ite c p q, x =>
    match evalB σ c with
    | .error e => .error (.expr e)
    | .ok true => run σ p x
    | .ok false => run σ q x
  | _, _, .both p q, x =>
    match run σ p x with
    | .error e => .error e
    | .ok y =>
      match run σ q x with
      | .error e => .error e
      | .ok z => .ok (y, z)
  | _, _, .fst, x => .ok x.1
  | _, _, .snd, x => .ok x.2
  | _, _, .guard p, x =>
    match violations p x with
    | .error e => .error (.expr e)
    | .ok [] => .ok (.accepted x)
    | .ok vs => .ok (.rejected .guard vs)
  | _, _, .accept, x => .ok (.accepted x)
  | _, _, .reject r, _ => .ok (.rejected (.reject r) [])
  | _, _, .compute e, _ => liftP (evalI σ e)
  | _, _, .aggregate m g, x => aggC σ g (m.get x)
  | _, _, .require m g op k, x =>
    match aggC σ g (m.get x) with
    | .error e => .error e
    | .ok v =>
      match evalI σ k with
      | .error e => .error (.expr e)
      | .ok bound => if op.eval v bound then .ok (.accepted x) else .ok (.rejected .require [])

/-- `partition p` (derived): `both (filter p) (filter (not p))`. -/
def Pol.partition (p : BExpr) : Pol .set (.pair .set .set) := .both (.filter p) (.filter (.not p))

/-! ## The observable output and the candidates a value holds -/

/-- The candidates a value holds: every candidate of a set, ranking or
selection; the selected ones of an allocation or packing; the accepted
value's candidates; both components of a pair. -/
def cands : {t : Ty} → t.denote → List Cand
  | .set, x => x
  | .ranked, x => x
  | .sel, x => x
  | .alloc, x => x.selected
  | .packing, x => x.selected
  | .int, _ => []
  | .verdict _, .accepted y => cands y
  | .verdict _, .rejected _ _ => []
  | .pair _ _, (y, z) => cands y ++ cands z

/-- Literals of an aggregate are 64-bit. -/
def Agg.WF : Agg → Prop
  | .count => True
  | .sum e => WFI e
  | .minOr e d => WFI e ∧ WFI d
  | .maxOr e d => WFI e ∧ WFI d

/-- Well-formed policies (`Check.policy`, the parts that matter here):
counts are non-negative, a packing has distinct resource names, and every
literal is 64-bit. -/
def Pol.WF : {a b : Ty} → Pol a b → Prop
  | _, _, .id => True
  | _, _, .seq p q => p.WF ∧ q.WF
  | _, _, .filter p => WFB p
  | _, _, .rank ks => ∀ k ∈ ks, WFQ k.e
  | _, _, .take k => 0 ≤ k
  | _, _, .best ks => ∀ k ∈ ks, WFQ k.e
  | _, _, .greedy c b => WFI c ∧ WFI b
  | _, _, .pack rs => rs ≠ [] ∧ (rs.map Res.name).Nodup ∧ ∀ r ∈ rs, WFI r.demand ∧ WFI r.limit
  | _, _, .ite c p q => WFB c ∧ p.WF ∧ q.WF
  | _, _, .both p q => p.WF ∧ q.WF
  | _, _, .fst => True
  | _, _, .snd => True
  | _, _, .guard p => WFB p
  | _, _, .accept => True
  | _, _, .reject _ => True
  | _, _, .compute e => WFI e
  | _, _, .aggregate _ g => g.WF
  | _, _, .require _ g _ k => g.WF ∧ WFI k

end PolicyAlgebra
