import PolicyAlgebra.Memory

/-!
# M1 · Transitions, footprints and non-interference

Model of `lib/transition.ml` (`delta`, `reads`, `writes`), `lib/cell.ml`
(footprints) and `lib/compose.ml` (`par`, `seq`, `non_interfering`).
Specification: `docs/stateful-semantics.md` §2–§5.

Expressions are abstracted as **readers**: a function of the environment
together with its declared read footprint. That a reader's result depends
only on the memory its footprint names is Assumption **A2** (true
classifications), stated as `Reader.Sound` and taken as a hypothesis.
Readers are functions, so Assumption **A3** (deterministic getters) is built
into the model.
-/

namespace PolicyAlgebra

open Delta


variable {S O M Cell Loc V Key E : Type} [DecidableEq Cell] [DecidableEq Loc]

/-- An environment `(s, m, o)`. -/
structure Env (S M O : Type) where
  s : S
  m : M
  o : O

/-- A read footprint (`Cell.footprint`). -/
inductive FP (Loc : Type)
  | within (ls : List Loc)
  | unbounded

namespace FP

def union : FP Loc → FP Loc → FP Loc
  | within a, within b => within (a ++ b)
  | _, _ => unbounded

/-- `Cell.disjoint`: false whenever either side is unbounded. -/
def Disjoint : FP Loc → FP Loc → Prop
  | within a, within b => ∀ l ∈ a, l ∉ b
  | _, _ => False

end FP

/-- The system a transition runs in: the memory lens, the location of each
cell, table entries and the selection recorded in an outcome. That an entry
of table `T` lies in `T` (`Memory.entry_cell`) is `Sys.EntryLoc`. -/
structure Sys (M Cell Loc V Key O : Type) where
  L : Lens M Cell V
  loc : Cell → Loc
  entry : Loc → Key → Cell
  selected : O → List Key

/-- Entries of a table are cells of that table. -/
def Sys.EntryLoc (sys : Sys M Cell Loc V Key O) : Prop := ∀ T k, sys.loc (sys.entry T k) = T

variable (sys : Sys M Cell Loc V Key O)

/-- Two memories agree on a footprint. -/
def Agree : FP Loc → M → M → Prop
  | .within ls, m, m' => ∀ c, sys.loc c ∈ ls → sys.L.get m c = sys.L.get m' c
  | .unbounded, m, m' => m = m'

/-- An expression, abstracted: its meaning and its declared reads. -/
structure Reader (S M O E α : Type) (Loc : Type) where
  run : Env S M O → Except E α
  reads : FP Loc

/-- **A2** for one reader: its classification is true. -/
def Reader.Sound {α : Type} (r : Reader S M O E α Loc) : Prop :=
  ∀ s o m m', Agree sys r.reads m m' → r.run ⟨s, m, o⟩ = r.run ⟨s, m', o⟩

/-- Transition syntax (`Transition.t`). -/
inductive Tr (S M O E Cell Loc V Key : Type)
  | set (c : Cell) (e : Reader S M O E V Loc)
  | setEach (T : Loc) (reads : FP Loc) (e : Key → Env S M O → Except E V)
  | when (c : Reader S M O E Bool Loc) (t : Tr S M O E Cell Loc V Key)
  | all (ts : List (Tr S M O E Cell Loc V Key))
  | seq (a b : Tr S M O E Cell Loc V Key)

/-- Transition failures: an expression's error, or a conflicting write. -/
inductive TErr (E Cell : Type)
  | eval (e : E)
  | conflict (c : Cell)

/-- Union a list of deltas left to right (`All`, after evaluating every part). -/
def unionAll (ds : List (Delta Cell V)) : Except (TErr E Cell) (Delta Cell V) :=
  ds.foldlM (fun acc d => (union acc d).mapError TErr.conflict) []

def liftE {α : Type} : Except E α → Except (TErr E Cell) α := Except.mapError TErr.eval

mutual
/-- `Transition.delta`: the writes a transition proposes, without changing
memory. -/
def delta : Tr S M O E Cell Loc V Key → Env S M O → Except (TErr E Cell) (Delta Cell V)
  | .set c e, env => (liftE (e.run env)).map fun v => [(c, v)]
  | .setEach T _ e, env =>
      liftE ((sys.selected env.o).mapM fun k => (e k env).map fun v => (sys.entry T k, v))
  | .when c t, env =>
      match c.run env with
      | .error x => .error (.eval x)
      | .ok true => delta t env
      | .ok false => .ok []
  | .all ts, env =>
      match deltas ts env with
      | .error x => .error x
      | .ok ds => unionAll ds
  | .seq a b, env =>
      match delta a env with
      | .error x => .error x
      | .ok da =>
        match delta b ⟨env.s, apply sys.L env.m da, env.o⟩ with
        | .error x => .error x
        | .ok db => .ok (override da db)

/-- Evaluate every part, in order; the first error is the result. -/
def deltas : List (Tr S M O E Cell Loc V Key) → Env S M O → Except (TErr E Cell) (List (Delta Cell V))
  | [], _ => .ok []
  | t :: ts, env =>
      match delta t env with
      | .error x => .error x
      | .ok d =>
        match deltas ts env with
        | .error x => .error x
        | .ok ds => .ok (d :: ds)
end

mutual
/-- `R(t)`: the read footprint. -/
def reads : Tr S M O E Cell Loc V Key → FP Loc
  | .set _ e => e.reads
  | .setEach _ r _ => r
  | .when c t => c.reads.union (reads t)
  | .all ts => readsList ts
  | .seq a b => (reads a).union (reads b)

def readsList : List (Tr S M O E Cell Loc V Key) → FP Loc
  | [] => .within []
  | t :: ts => (reads t).union (readsList ts)
end

mutual
/-- `W(t)`: the locations written. -/
def writes : Tr S M O E Cell Loc V Key → List Loc
  | .set c _ => [sys.loc c]
  | .setEach T _ _ => [T]
  | .when _ t => writes t
  | .all ts => writesList ts
  | .seq a b => writes a ++ writes b

def writesList : List (Tr S M O E Cell Loc V Key) → List Loc
  | [] => []
  | t :: ts => writes t ++ writesList ts
end

mutual
/-- **A2** for every reader of a transition. -/
def AllSound : Tr S M O E Cell Loc V Key → Prop
  | .set _ e => Reader.Sound sys e
  | .setEach _ r e => ∀ k, Reader.Sound sys ⟨e k, r⟩
  | .when c t => Reader.Sound sys c ∧ AllSound t
  | .all ts => AllSoundList ts
  | .seq a b => AllSound a ∧ AllSound b

def AllSoundList : List (Tr S M O E Cell Loc V Key) → Prop
  | [] => True
  | t :: ts => AllSound t ∧ AllSoundList ts
end

end PolicyAlgebra
