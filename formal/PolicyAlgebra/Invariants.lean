import PolicyAlgebra.Stateful
import PolicyAlgebra.TransitionLaws
import PolicyAlgebra.Witness

/-!
# M4 · Memory invariants across decision epochs

A memory invariant is a predicate on each cell's value (`Inv c v`), such as
"the counter lies in its contract's range". Memory satisfies it when every
cell does (`Holds`). This module states when it is preserved:

* **Writes** (`apply_holds`): committing a delta whose every write satisfies
  the invariant (`Good`) preserves it. Cells not written keep their value.
* **Transitions** (`delta_good`): a transition proposes a good delta from a
  memory that satisfies the invariant if each write site writes a good value
  whenever the memory it reads satisfies the invariant (`TrInv`). For `seq`
  the second part reads the memory the first proposed, which satisfies the
  invariant by `apply_holds`, so the condition is checked against
  invariant-satisfying memories only.
* **Steps and compositions** (`step_good`, `stepC_good`, `reactC_good`): the
  same holds for a component's step, for `par` and `seq` trees, and for
  event transitions.
* **Epochs** (`runEpochs_holds`): starting from a memory that satisfies the
  invariant, every memory committed by a sequence of decision and event
  epochs satisfies it. A failed epoch commits nothing: the run stops with the
  memories committed so far (`runEpochs_error`), as `Stateful.simulate` does.

**Connection to the range analysis** (`write_in_range`): if a write's
right-hand side is analysed under an environment that contains the current
valuation (memory included) and its abstract range is a subset of the
invariant's range, every value it evaluates to lies in the range. That is
the per-write check `Analysis.transition` performs (`preserved =
subset written assumed`), with the cells' facts taken from their contracts.
The OCaml walk's threading of facts through `seq` and `all` is not
modelled here (Test: `Analysis.transition` tests).

**Boundary** (`rel_counterexample`): the conditions are for per-cell
invariants. A relational invariant (across cells) is not preserved by
`all` even when every part preserves it alone: `all [x := y, y := x]` from
`x < y` gives `x > y`.

Specification: `docs/stateful-semantics.md` §5 (*Memory invariants*) and
`docs/analysis.md` §8.
-/

set_option linter.unusedSectionVars false

namespace PolicyAlgebra

open Delta

variable {S O M Cell Loc V Key E : Type} [DecidableEq Cell] [DecidableEq Loc]
variable (sys : Sys M Cell Loc V Key O)

local notation "Tx" => Tr S M O E Cell Loc V Key
local notation "CT" => Comp S O M Cell Loc V Key E

variable (Inv : Cell → V → Prop)

/-- Every cell of `m` satisfies the invariant. -/
def Holds (m : M) : Prop := ∀ c, Inv c (sys.L.get m c)

/-- Every write of `d` satisfies the invariant. -/
def Good (d : Delta Cell V) : Prop := ∀ w ∈ d, Inv w.1 w.2

theorem lookup_mem : ∀ {d : Delta Cell V} {c : Cell} {v : V}, Delta.lookup d c = some v → (c, v) ∈ d := by
  intro d c v h
  unfold Delta.lookup at h
  cases hf : d.reverse.find? (fun w => decide (w.1 = c)) with
  | none => rw [hf] at h; cases h
  | some w =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
    have hc : w.1 = c := by simpa using List.find?_some hf
    obtain ⟨c', v'⟩ := w
    simp only at hc h
    subst hc; subst h; exact hm

/-- Committing a good delta preserves the invariant. -/
theorem apply_holds {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) {m : M}
    {d : Delta Cell V} (hm : Holds sys Inv m) (hd : Good Inv d) : Holds sys Inv (apply sys.L m d) := by
  intro c
  subst hs
  rw [get_apply hL]
  cases hl : Delta.lookup d c with
  | none => exact hm c
  | some v => exact hd _ (lookup_mem hl)

theorem good_append {d₁ d₂ : Delta Cell V} (h1 : Good Inv d₁) (h2 : Good Inv d₂) :
    Good Inv (d₁ ++ d₂) := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · exact h1 w hw
  · exact h2 w hw

theorem good_override {d₁ d₂ : Delta Cell V} (h1 : Good Inv d₁) (h2 : Good Inv d₂) :
    Good Inv (override d₁ d₂) :=
  good_append Inv (fun w hw => h1 w (List.mem_of_mem_filter hw)) h2

mutual
/-- Every write site of a transition writes a value satisfying the
invariant, whenever the memory it reads satisfies it. -/
def TrInv : Tx → Prop
  | .set c e => ∀ env v, Holds sys Inv env.m → e.run env = .ok v → Inv c v
  | .setEach T _ e => ∀ k env v, Holds sys Inv env.m → e k env = .ok v → Inv (sys.entry T k) v
  | .when _ t => TrInv t
  | .all ts => TrInvList ts
  | .seq a b => TrInv a ∧ TrInv b

def TrInvList : List Tx → Prop
  | [] => True
  | t :: ts => TrInv t ∧ TrInvList ts
end

mutual
/-- A transition run from a memory that satisfies the invariant proposes a
good delta. -/
theorem delta_good {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) :
    ∀ (t : Tx) (env : Env S M O) (d : Delta Cell V), TrInv sys Inv t → Holds sys Inv env.m →
      delta sys t env = .ok d → Good Inv d
  | .set c e, env, d, hT, hm, h => by
      simp only [delta, liftE] at h
      cases he : e.run env with
      | error x => simp [he, Except.mapError, Except.map] at h
      | ok v =>
        simp [he, Except.mapError, Except.map] at h
        subst h
        intro w hw
        simp only [List.mem_singleton] at hw
        subst hw
        exact hT env v hm he
  | .setEach T r e, env, d, hT, hm, h => by
      simp only [delta, liftE] at h
      cases hmap : (sys.selected env.o).mapM
          (fun k => (e k env).map fun v => (sys.entry T k, v)) with
      | error x => simp [hmap, Except.mapError] at h
      | ok ws =>
        simp [hmap, Except.mapError] at h
        subst h
        intro w hw
        obtain ⟨k, -, hk⟩ := mapM_mem hmap w hw
        cases hek : e k env with
        | error x => simp [hek, Except.map] at hk
        | ok v =>
          simp [hek, Except.map] at hk
          rw [← hk]
          exact hT k env v hm hek
  | .when c t, env, d, hT, hm, h => by
      rw [delta_when] at h
      cases hc : c.run env with
      | error x => simp [hc] at h
      | ok b =>
        cases b
        · simp [hc] at h; subst h; intro w hw; cases hw
        · simp only [hc] at h; exact delta_good hL hs t env d hT hm h
  | .all ts, env, d, hT, hm, h => by
      rw [delta_all] at h
      cases hds : deltas sys ts env with
      | error x => simp [hds, bind, Except.bind] at h
      | ok ds =>
        simp only [hds, bind, Except.bind] at h
        rw [unionAll_ok h]
        intro w hw
        obtain ⟨d', hd', hw'⟩ := List.mem_flatten.mp hw
        exact deltas_good hL hs ts env ds hT hm hds d' hd' w hw'
  | .seq a b, env, d, hT, hm, h => by
      rw [delta_seq] at h
      cases ha : delta sys a env with
      | error x => simp [ha, bind, Except.bind] at h
      | ok da =>
        have gA := delta_good hL hs a env da hT.1 hm ha
        cases hb : delta sys b ⟨env.s, apply sys.L env.m da, env.o⟩ with
        | error x => simp [ha, hb, bind, Except.bind] at h
        | ok db =>
          simp [ha, hb, bind, Except.bind] at h
          subst h
          exact good_override Inv gA
            (delta_good hL hs b _ db hT.2 (apply_holds sys Inv hL hs hm gA) hb)

theorem deltas_good {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) :
    ∀ (ts : List Tx) (env : Env S M O) (ds : List (Delta Cell V)), TrInvList sys Inv ts →
      Holds sys Inv env.m → deltas sys ts env = .ok ds → ∀ d ∈ ds, Good Inv d
  | [], env, ds, _, _, h, d, hd => by
      simp [deltas] at h; subst h; simp at hd
  | t :: ts, env, ds, hT, hm, h, d, hd => by
      rw [deltas_cons] at h
      cases h1 : delta sys t env with
      | error x => simp [h1, bind, Except.bind] at h
      | ok d₁ =>
        cases h2 : deltas sys ts env with
        | error x => simp [h1, h2, bind, Except.bind] at h
        | ok ds' =>
          simp [h1, h2, bind, Except.bind] at h
          subst h
          rcases List.mem_cons.mp hd with rfl | hd
          · exact delta_good hL hs t env _ hT.1 hm h1
          · exact deltas_good hL hs ts env ds' hT.2 hm h2 d hd
end

/-- A step from a memory that satisfies the invariant commits a memory that
does. -/
theorem step_good {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) {Y : Type}
    (A : Component S O M Cell Loc V Key E Y) (hT : TrInv sys Inv A.tr) {s : S} {m : M} {y : Y}
    {d : Delta Cell V} (hm : Holds sys Inv m) (h : step sys A s m = .ok (y, d)) :
    Good Inv d ∧ Holds sys Inv (apply sys.L m d) := by
  simp only [step] at h
  cases hd : A.decide s m with
  | error x => rw [hd] at h; cases h
  | ok y' =>
    rw [hd] at h
    simp only at h
    cases ht : delta sys A.tr ⟨s, m, A.obs y'⟩ with
    | error x => rw [ht] at h; cases h
    | ok d' =>
      rw [ht] at h
      cases h
      have g := delta_good sys Inv hL hs A.tr _ _ hT hm ht
      exact ⟨g, apply_holds sys Inv hL hs hm g⟩

/-- The invariant condition for every decision and event transition of a
composition. -/
def TrInvC : {Y : Type} → CT Y → Prop
  | _, .atom a => TrInv sys Inv a.tr ∧ TrInv sys Inv a.ev
  | _, .par A B => TrInvC A ∧ TrInvC B
  | _, .seq A B => TrInvC A ∧ TrInvC B

theorem stepC_good {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) :
    ∀ {Y : Type} (A : CT Y), TrInvC sys Inv A → ∀ {s : S} {m : M} {y : Y} {d : Delta Cell V},
      Holds sys Inv m → stepC sys A s m = .ok (y, d) → Good Inv d
  | _, .atom a, hT, s, m, y, d, hm, h => (step_good sys Inv hL hs a.toComponent hT.1 hm h).1
  | _, .par A B, hT, s, m, y, d, hm, h => by
    simp only [stepC] at h
    cases ha : stepC sys A s m with
    | error x => rw [ha] at h; cases h
    | ok p =>
      obtain ⟨ya, da⟩ := p
      rw [ha] at h; simp only at h
      cases hb : stepC sys B s m with
      | error x => rw [hb] at h; cases h
      | ok q =>
        obtain ⟨yb, db⟩ := q
        rw [hb] at h; simp only at h
        cases hu : union da db with
        | error x => rw [hu] at h; cases h
        | ok d' =>
          rw [hu] at h; cases h
          obtain ⟨-, rfl⟩ := (union_ok_iff _ _ _).1 hu
          exact good_append Inv (stepC_good hL hs A hT.1 hm ha) (stepC_good hL hs B hT.2 hm hb)
  | _, .seq A B, hT, s, m, y, d, hm, h => by
    simp only [stepC] at h
    cases ha : stepC sys A s m with
    | error x => rw [ha] at h; cases h
    | ok p =>
      obtain ⟨ya, da⟩ := p
      rw [ha] at h; simp only at h
      have gA := stepC_good hL hs A hT.1 hm ha
      cases hb : stepC sys B s (apply sys.L m da) with
      | error x => rw [hb] at h; cases h
      | ok q =>
        obtain ⟨yb, db⟩ := q
        rw [hb] at h; cases h
        exact good_override Inv gA (stepC_good hL hs B hT.2 (apply_holds sys Inv hL hs hm gA) hb)

theorem reactC_good {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) :
    ∀ {Y : Type} (A : CT Y), TrInvC sys Inv A → ∀ {s : S} {oe : O} {m : M} {d : Delta Cell V},
      Holds sys Inv m → reactC sys A s oe m = .ok d → Good Inv d
  | _, .atom a, hT, s, oe, m, d, hm, h => delta_good sys Inv hL hs a.ev _ _ hT.2 hm h
  | _, .par A B, hT, s, oe, m, d, hm, h => by
    simp only [reactC] at h
    cases ha : reactC sys A s oe m with
    | error x => rw [ha] at h; cases h
    | ok da =>
      rw [ha] at h; simp only at h
      cases hb : reactC sys B s oe m with
      | error x => rw [hb] at h; cases h
      | ok db =>
        rw [hb] at h; simp only at h
        cases hu : union da db with
        | error x => rw [hu] at h; cases h
        | ok d' =>
          rw [hu] at h; cases h
          obtain ⟨-, rfl⟩ := (union_ok_iff _ _ _).1 hu
          exact good_append Inv (reactC_good hL hs A hT.1 hm ha) (reactC_good hL hs B hT.2 hm hb)
  | _, .seq A B, hT, s, oe, m, d, hm, h => by
    simp only [reactC] at h
    cases ha : reactC sys A s oe m with
    | error x => rw [ha] at h; cases h
    | ok da =>
      rw [ha] at h; simp only at h
      have gA := reactC_good hL hs A hT.1 hm ha
      cases hb : reactC sys B s oe (apply sys.L m da) with
      | error x => rw [hb] at h; cases h
      | ok db =>
        rw [hb] at h; cases h
        exact good_override Inv gA (reactC_good hL hs B hT.2 (apply_holds sys Inv hL hs hm gA) hb)

/-! ## Epochs -/

/-- One epoch: a decision on a snapshot, or an event. -/
inductive Epoch (S O : Type)
  | decide (s : S)
  | event (s : S) (o : O)

/-- Run epochs from a memory, committing each epoch's delta. The memories
committed, in order, and the first failure if any; a failed epoch commits
nothing and ends the run (`Stateful.simulate`). -/
def runEpochs {Y : Type} (A : CT Y) : M → List (Epoch S O) → List M × Option (TErr E Cell)
  | _, [] => ([], none)
  | m, .decide s :: es =>
    match stepC sys A s m with
    | .error x => ([], some x)
    | .ok (_, d) =>
      let r := runEpochs A (apply sys.L m d) es
      (apply sys.L m d :: r.1, r.2)
  | m, .event s o :: es =>
    match reactC sys A s o m with
    | .error x => ([], some x)
    | .ok d =>
      let r := runEpochs A (apply sys.L m d) es
      (apply sys.L m d :: r.1, r.2)

/-- A failed epoch commits nothing. -/
theorem runEpochs_error {Y : Type} (A : CT Y) (m : M) (s : S) (es : List (Epoch S O))
    (x : TErr E Cell) (h : stepC sys A s m = .error x) :
    runEpochs sys A m (.decide s :: es) = ([], some x) := by
  simp only [runEpochs, h]

/-- **Invariant preservation across epochs.** From a memory that satisfies
the invariant, every committed memory satisfies it, if every write site of
every decision and event transition writes values satisfying the invariant
whenever the memory it reads does. -/
theorem runEpochs_holds {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) {Y : Type}
    (A : CT Y) (hT : TrInvC sys Inv A) :
    ∀ (m : M) (es : List (Epoch S O)), Holds sys Inv m → ∀ m' ∈ (runEpochs sys A m es).1, Holds sys Inv m'
  | _, [], _, m', hm' => by simp [runEpochs] at hm'
  | m, .decide s :: es, hm, m', hm' => by
    simp only [runEpochs] at hm'
    cases h : stepC sys A s m with
    | error x => rw [h] at hm'; simp at hm'
    | ok p =>
      obtain ⟨y, d⟩ := p
      rw [h] at hm'
      have hm1 := apply_holds sys Inv hL hs hm (stepC_good sys Inv hL hs A hT hm h)
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact hm1
      · exact runEpochs_holds hL hs A hT _ es hm1 m' hm'
  | m, .event s o :: es, hm, m', hm' => by
    simp only [runEpochs] at hm'
    cases h : reactC sys A s o m with
    | error x => rw [h] at hm'; simp at hm'
    | ok d =>
      rw [h] at hm'
      have hm1 := apply_holds sys Inv hL hs hm (reactC_good sys Inv hL hs A hT hm h)
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact hm1
      · exact runEpochs_holds hL hs A hT _ es hm1 m' hm'

/-! ## Connection to the range analysis -/

/-- A write whose right-hand side's abstract range, under an environment
that contains the current valuation, is a subset of the invariant's range
writes a value in that range (S1 conclusion 1). -/
theorem write_in_range {ρ : Valuation} (hd : ρ.DrawOK) {En : AEnv} {e : IExpr} (hwf : WFI e)
    (hE : InEnv ρ En) {v : ℤ} (hv : evalI ρ e = .ok v) {R : Ival}
    (hsub : Ival.subset (absI En e).v R) : Ival.mem v R := by
  have h := soundI hd e En hwf hE
  rw [hv] at h
  exact mem_of_subset hsub h.2

/-! ## Boundary: relational invariants -/

/-- Two cells `x` (`false`) and `y` (`true`) in a memory of functions. -/
def relSys : Sys (Bool → ℤ) Bool Bool ℤ Unit Unit where
  L := ⟨fun m c => m c, fun m c v => Function.update m c v⟩
  loc := id
  entry := fun T _ => T
  selected := fun _ => []

/-- `x := y`. -/
def setXY : Tr Unit (Bool → ℤ) Unit Empty Bool Bool ℤ Unit :=
  .set false ⟨fun env => .ok (env.m true), .within [true]⟩

/-- `y := x`. -/
def setYX : Tr Unit (Bool → ℤ) Unit Empty Bool Bool ℤ Unit :=
  .set true ⟨fun env => .ok (env.m false), .within [false]⟩

/-- `x ≤ y`. -/
def RelInv (m : Bool → ℤ) : Prop := m false ≤ m true

/-- **Counterexample.** Each of `x := y` and `y := x` preserves `x ≤ y` on
its own, but `all [x := y, y := x]` breaks it. -/
theorem rel_counterexample :
    (∀ m d, RelInv m → delta relSys setXY ⟨(), m, ()⟩ = .ok d → RelInv (apply relSys.L m d)) ∧
      (∀ m d, RelInv m → delta relSys setYX ⟨(), m, ()⟩ = .ok d → RelInv (apply relSys.L m d)) ∧
      ∃ m d, RelInv m ∧ delta relSys (.all [setXY, setYX]) ⟨(), m, ()⟩ = .ok d ∧
        ¬ RelInv (apply relSys.L m d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m d hm h
    simp only [delta, setXY, liftE] at h
    cases h
    simp [RelInv, apply, relSys, Function.update]
  · intro m d hm h
    simp only [delta, setYX, liftE] at h
    cases h
    simp [RelInv, apply, relSys, Function.update]
  · refine ⟨fun c => if c then 1 else 0, [(false, 1), (true, 0)], by simp [RelInv], rfl, ?_⟩
    simp [RelInv, apply, relSys, Function.update]

end PolicyAlgebra
