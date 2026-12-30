import PolicyAlgebra.Compose

/-!
# M4 · Composition trees and the policy laws P1, P2, P4–P7

Model of `lib/compose.ml` (`Atom`, `Par`, `Seq`, `step_delta`, `react_delta`,
`reads`, `writes`, `non_interfering`, `seq_to_par`) and `lib/stateful.ml`
(`step_delta`, `react_delta`, `of_pure`). Specification:
`docs/stateful-semantics.md` §3 and §5 (*Policies*).

An atom is a stateful policy: a decision, a summarizer, a decision transition
and an event transition (`Component` of M1 plus `ev`). The decision is
abstract here (any reader of snapshot and memory with a declared footprint);
`Policy.lean` gives the pure policies that OCaml uses for it.

Relations (`docs/stateful-semantics.md` §4): `≡` is equality of results;
`≈s` (`SimS`) is "one side succeeds iff the other does, and where both do the
decisions correspond and the proposed deltas are equivalent" (`Delta.Equiv`:
the same final value for every cell, so the same memory after commit, as
observed by `get`).
-/

set_option linter.unusedSectionVars false

namespace PolicyAlgebra

open Delta

variable {S O M Cell Loc V Key E : Type} [DecidableEq Cell] [DecidableEq Loc]
variable (sys : Sys M Cell Loc V Key O)

local notation "Tx" => Tr S M O E Cell Loc V Key

/-- A stateful policy: a component with an event transition (`on_event`). -/
structure Atom (S O M Cell Loc V Key E Y : Type) extends Component S O M Cell Loc V Key E Y where
  ev : Tr S M O E Cell Loc V Key

/-- A composition (`Compose.t`). -/
inductive Comp (S O M Cell Loc V Key E : Type) : Type → Type 1
  | atom {Y : Type} (a : Atom S O M Cell Loc V Key E Y) : Comp S O M Cell Loc V Key E Y
  | par {Y Z : Type} (A : Comp S O M Cell Loc V Key E Y) (B : Comp S O M Cell Loc V Key E Z) :
      Comp S O M Cell Loc V Key E (Y × Z)
  | seq {Y Z : Type} (A : Comp S O M Cell Loc V Key E Y) (B : Comp S O M Cell Loc V Key E Z) :
      Comp S O M Cell Loc V Key E (Y × Z)

local notation "CT" => Comp S O M Cell Loc V Key E

/-- `Compose.step_delta`. -/
def stepC : {Y : Type} → CT Y → S → M → Except (TErr E Cell) (Y × Delta Cell V)
  | _, .atom a, s, m => step sys a.toComponent s m
  | _, .par A B, s, m =>
    match stepC A s m with
    | .error x => .error x
    | .ok (ya, da) =>
      match stepC B s m with
      | .error x => .error x
      | .ok (yb, db) =>
        match union da db with
        | .error c => .error (.conflict c)
        | .ok d => .ok ((ya, yb), d)
  | _, .seq A B, s, m =>
    match stepC A s m with
    | .error x => .error x
    | .ok (ya, da) =>
      match stepC B s (apply sys.L m da) with
      | .error x => .error x
      | .ok (yb, db) => .ok ((ya, yb), override da db)

/-- `Compose.react_delta`: the event transitions, combined the same way. -/
def reactC : {Y : Type} → CT Y → S → O → M → Except (TErr E Cell) (Delta Cell V)
  | _, .atom a, s, oe, m => delta sys a.ev ⟨s, m, oe⟩
  | _, .par A B, s, oe, m =>
    match reactC A s oe m with
    | .error x => .error x
    | .ok da =>
      match reactC B s oe m with
      | .error x => .error x
      | .ok db =>
        match union da db with
        | .error c => .error (.conflict c)
        | .ok d => .ok d
  | _, .seq A B, s, oe, m =>
    match reactC A s oe m with
    | .error x => .error x
    | .ok da =>
      match reactC B s oe (apply sys.L m da) with
      | .error x => .error x
      | .ok db => .ok (override da db)

/-- `R(A) = R(D) ∪ R(T) ∪ R(E)` (`Stateful.reads`, `Compose.reads`). -/
def readsC : {Y : Type} → CT Y → FP Loc
  | _, .atom a => (a.decideReads.union (reads a.tr)).union (reads a.ev)
  | _, .par A B => (readsC A).union (readsC B)
  | _, .seq A B => (readsC A).union (readsC B)

/-- `W(A) = W(T) ∪ W(E)` (`Stateful.writes`, `Compose.writes`). -/
def writesC : {Y : Type} → CT Y → List Loc
  | _, .atom a => writes sys a.tr ++ writes sys a.ev
  | _, .par A B => writesC A ++ writesC B
  | _, .seq A B => writesC A ++ writesC B

/-- **A2** for every atom: its classifications are true. -/
def SoundC : {Y : Type} → CT Y → Prop
  | _, .atom a => a.toComponent.Sound sys ∧ AllSound sys a.ev
  | _, .par A B => SoundC A ∧ SoundC B
  | _, .seq A B => SoundC A ∧ SoundC B

/-- `Compose.non_interfering A B`: `disjoint(W(A), R(B) ∪ W(B))`. -/
def NI {Y Z : Type} (A : CT Y) (B : CT Z) : Prop :=
  FP.Disjoint (.within (writesC sys A)) ((readsC B).union (.within (writesC sys B)))

/-- `Cell.disjoint`, as a test. -/
def FP.disjointB : FP Loc → FP Loc → Bool
  | .within a, .within b => a.all fun l => !(decide (l ∈ b))
  | _, _ => false

theorem FP.disjointB_iff (F G : FP Loc) : FP.disjointB F G = true ↔ FP.Disjoint F G := by
  cases F <;> cases G <;> simp [FP.disjointB, FP.Disjoint]

/-- `Compose.seq_to_par`: replace `seq` by `par` wherever P3's condition
holds, bottom-up. -/
def seqToPar : {Y : Type} → CT Y → CT Y
  | _, .atom a => .atom a
  | _, .par A B => .par (seqToPar A) (seqToPar B)
  | _, .seq A B =>
    if FP.disjointB (.within (writesC sys (seqToPar A)))
        ((readsC (seqToPar B)).union (.within (writesC sys (seqToPar B))))
    then .par (seqToPar A) (seqToPar B) else .seq (seqToPar A) (seqToPar B)

/-- `≈s`: the same successes; where both succeed, decisions related by `f`
and equivalent deltas. -/
def SimS {ε α β : Type} (f : α → β) (r : Except ε (α × Delta Cell V))
    (r' : Except ε (β × Delta Cell V)) : Prop :=
  ((∃ v, r = .ok v) ↔ (∃ v, r' = .ok v)) ∧
    ∀ y d y' d', r = .ok (y, d) → r' = .ok (y', d') → f y = y' ∧ Equiv d d'

theorem union_ok_iff' (d₁ d₂ : Delta Cell V) :
    (∃ d, union d₁ d₂ = .ok d) ↔ ∀ c ∈ dom d₂, c ∉ dom d₁ := by
  constructor
  · rintro ⟨d, h⟩; exact ((union_ok_iff _ _ _).1 h).1
  · intro h; exact ⟨d₁ ++ d₂, (union_ok_iff _ _ _).2 ⟨h, rfl⟩⟩

/-! ## P1 -/

/-- **P1.** `par A B ≈s swap ∘ par B A`. Which component's error, or which
conflicting cell, is reported can differ. -/
theorem p1 {Y Z : Type} (A : CT Y) (B : CT Z) (s : S) (m : M) :
    SimS Prod.swap (stepC sys (.par A B) s m) (stepC sys (.par B A) s m) := by
  simp only [stepC]
  cases ha : stepC sys A s m with
  | error x =>
    cases hb : stepC sys B s m with
    | error y => exact ⟨by simp, by simp⟩
    | ok q => obtain ⟨yb, db⟩ := q; exact ⟨by simp, by simp⟩
  | ok p =>
    obtain ⟨ya, da⟩ := p
    cases hb : stepC sys B s m with
    | error y => exact ⟨by simp, by simp⟩
    | ok q =>
      obtain ⟨yb, db⟩ := q
      simp only
      cases h1 : union da db with
      | ok d =>
        obtain ⟨d', h2, heq⟩ := d3_comm da db d h1
        rw [h2]
        refine ⟨by simp, ?_⟩
        intro y1 e1 y2 e2 r1 r2
        cases r1; cases r2; exact ⟨rfl, heq⟩
      | error c =>
        cases h2 : union db da with
        | ok d' =>
          obtain ⟨d, h3, -⟩ := d3_comm db da d' h2
          rw [h1] at h3; cases h3
        | error c' => exact ⟨by simp, by simp⟩

/-! ## P2 -/

/-- **P2 (`seq`).** `seq` is associative up to re-pairing, errors included (≡). -/
theorem p2_seq {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) {X Y Z : Type}
    (A : CT X) (B : CT Y) (C : CT Z) (s : S) (m : M) :
    stepC sys (.seq (.seq A B) C) s m =
      match stepC sys (.seq A (.seq B C)) s m with
      | .error x => .error x
      | .ok ((ya, (yb, yc)), d) => .ok (((ya, yb), yc), d) := by
  subst hs
  simp only [stepC]
  cases ha : stepC sys A s m with
  | error x => rfl
  | ok p =>
    obtain ⟨ya, da⟩ := p
    simp only
    cases hb : stepC sys B s (apply sys.L m da) with
    | error x => rfl
    | ok q =>
      obtain ⟨yb, db⟩ := q
      simp only
      rw [d5 hL]
      cases stepC sys C s (apply sys.L (apply sys.L m da) db) with
      | error x => rfl
      | ok r => obtain ⟨yc, dc⟩ := r; simp [d2]

/-- **P2 (`par`).** `par` is associative up to re-pairing (≈s): the same
successes and the same delta; which conflict is reported can differ. -/
theorem p2_par {X Y Z : Type} (A : CT X) (B : CT Y) (C : CT Z) (s : S) (m : M) :
    SimS (fun (t : (X × Y) × Z) => (t.1.1, (t.1.2, t.2)))
      (stepC sys (.par (.par A B) C) s m) (stepC sys (.par A (.par B C)) s m) := by
  simp only [stepC]
  cases ha : stepC sys A s m with
  | error x =>
    cases hb : stepC sys B s m with
    | error y => cases hc : stepC sys C s m <;> exact ⟨by simp, by simp⟩
    | ok q =>
      obtain ⟨yb, db⟩ := q
      cases hc : stepC sys C s m with
      | error z => exact ⟨by simp, by simp⟩
      | ok r =>
        obtain ⟨yc, dc⟩ := r
        simp only
        cases union db dc <;> exact ⟨by simp, by simp⟩
  | ok p =>
    obtain ⟨ya, da⟩ := p
    cases hb : stepC sys B s m with
    | error y => cases hc : stepC sys C s m <;> exact ⟨by simp, by simp⟩
    | ok q =>
      obtain ⟨yb, db⟩ := q
      cases hc : stepC sys C s m with
      | error z => simp only; cases union da db <;> exact ⟨by simp, by simp⟩
      | ok r =>
        obtain ⟨yc, dc⟩ := r
        simp only
        -- Both sides succeed iff the three domains are pairwise disjoint,
        -- and then both deltas are `da ++ db ++ dc`.
        have key : ∀ d₁ d₂ : Delta Cell V, union d₁ d₂ = .ok (d₁ ++ d₂) ∨
            (∀ d, union d₁ d₂ ≠ .ok d) ∧ ¬ ∀ c ∈ dom d₂, c ∉ dom d₁ := by
          intro d₁ d₂
          by_cases h : ∀ c ∈ dom d₂, c ∉ dom d₁
          · exact Or.inl ((union_ok_iff _ _ _).2 ⟨h, rfl⟩)
          · exact Or.inr ⟨fun d hd => h ((union_ok_iff _ _ _).1 hd).1, h⟩
        have hdom : ∀ d₁ d₂ : Delta Cell V, dom (d₁ ++ d₂) = dom d₁ ++ dom d₂ := by
          intro d₁ d₂; simp [dom]
        rcases key da db with h1 | ⟨h1, n1⟩ <;> rcases key db dc with h2 | ⟨h2, n2⟩
        · rw [h1, h2]
          simp only
          rcases key (da ++ db) dc with h3 | ⟨h3, n3⟩ <;> rcases key da (db ++ dc) with h4 | ⟨h4, n4⟩
          · rw [h3, h4]; refine ⟨by simp, ?_⟩
            intro y1 e1 y2 e2 r1 r2; cases r1; cases r2
            exact ⟨rfl, by rw [List.append_assoc]; exact Equiv.refl _⟩
          · exfalso; apply n4; intro c hc hca
            rw [hdom] at hc
            rcases List.mem_append.1 hc with hc | hc
            · exact ((union_ok_iff _ _ _).1 h1).1 c hc hca
            · exact ((union_ok_iff _ _ _).1 h3).1 c hc (by rw [hdom]; exact List.mem_append_left _ hca)
          · exfalso; apply n3; intro c hc hcab
            rw [hdom] at hcab
            rcases List.mem_append.1 hcab with h | h
            · exact ((union_ok_iff _ _ _).1 h4).1 c (by rw [hdom]; exact List.mem_append_right _ hc) h
            · exact ((union_ok_iff _ _ _).1 h2).1 c hc h
          · cases hu3 : union (da ++ db) dc with
            | ok d => exact absurd hu3 (h3 d)
            | error c =>
              cases hu4 : union da (db ++ dc) with
              | ok d => exact absurd hu4 (h4 d)
              | error c' => exact ⟨by simp, by simp⟩
        · rw [h1]
          cases hu2 : union db dc with
          | ok d => exact absurd hu2 (h2 d)
          | error c =>
            simp only
            cases hu3 : union (da ++ db) dc with
            | error c' => exact ⟨by simp, by simp⟩
            | ok d =>
              exfalso; apply n2; intro c' hc hcb
              exact ((union_ok_iff _ _ _).1 hu3).1 c' hc (by rw [hdom]; exact List.mem_append_right _ hcb)
        · rw [h2]
          cases hu1 : union da db with
          | ok d => exact absurd hu1 (h1 d)
          | error c =>
            simp only
            cases hu4 : union da (db ++ dc) with
            | error c' => exact ⟨by simp, by simp⟩
            | ok d =>
              exfalso; apply n1; intro c' hc hca
              exact ((union_ok_iff _ _ _).1 hu4).1 c' (by rw [hdom]; exact List.mem_append_left _ hc) hca
        · cases hu1 : union da db with
          | ok d => exact absurd hu1 (h1 d)
          | error c =>
            cases hu2 : union db dc with
            | ok d => exact absurd hu2 (h2 d)
            | error c' => exact ⟨by simp, by simp⟩

/-! ## P3 for composition trees -/

theorem agree_three {F G H : FP Loc} {m m' : M} (h : Agree sys ((F.union G).union H) m m') :
    Agree sys F m m' ∧ Agree sys G m m' ∧ Agree sys H m m' := by
  obtain ⟨h1, h2⟩ := agree_union sys h
  obtain ⟨h3, h4⟩ := agree_union sys h1
  exact ⟨h3, h4, h2⟩

/-- **L1 for compositions.** A composition's step depends only on the
memory its read footprint names. -/
theorem stepC_agree {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) :
    ∀ {Y : Type} (A : CT Y), SoundC sys A → ∀ (s : S) (m m' : M), Agree sys (readsC A) m m' →
      stepC sys A s m = stepC sys A s m'
  | _, .atom a, hA, s, m, m', h => by
    obtain ⟨hD, hT, -⟩ := agree_three sys h
    simp only [stepC, step]
    rw [hA.1.1 s m m' hD]
    cases a.decide s m' with
    | error x => rfl
    | ok y =>
      simp only
      rw [l1 sys hL hs a.tr hA.1.2 s _ m m' hT]
  | _, .par A B, hA, s, m, m', h => by
    obtain ⟨h1, h2⟩ := agree_union sys h
    simp only [stepC]
    rw [stepC_agree hL hs A hA.1 s m m' h1, stepC_agree hL hs B hA.2 s m m' h2]
  | _, .seq A B, hA, s, m, m', h => by
    obtain ⟨h1, h2⟩ := agree_union sys h
    simp only [stepC]
    rw [stepC_agree hL hs A hA.1 s m m' h1]
    cases stepC sys A s m' with
    | error x => rfl
    | ok p =>
      obtain ⟨ya, da⟩ := p
      simp only
      rw [stepC_agree hL hs B hA.2 s _ _ (agree_apply sys hL hs h2 da)]

/-- **L2 for compositions.** A step writes only cells of its write footprint. -/
theorem stepC_cells (hE : sys.EntryLoc) :
    ∀ {Y : Type} (A : CT Y) {s : S} {m : M} {y : Y} {d : Delta Cell V},
      stepC sys A s m = .ok (y, d) → ∀ c ∈ dom d, sys.loc c ∈ writesC sys A
  | _, .atom a, s, m, y, d, h, c, hc => by
    simp only [writesC]
    exact List.mem_append_left _ (step_cells sys hE a.toComponent h c hc)
  | _, .par A B, s, m, y, d, h, c, hc => by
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
          simp only [writesC]
          simp only [dom, List.map_append, List.mem_append] at hc
          rcases hc with hc | hc
          · exact List.mem_append_left _ (stepC_cells hE A ha c hc)
          · exact List.mem_append_right _ (stepC_cells hE B hb c hc)
  | _, .seq A B, s, m, y, d, h, c, hc => by
    simp only [stepC] at h
    cases ha : stepC sys A s m with
    | error x => rw [ha] at h; cases h
    | ok p =>
      obtain ⟨ya, da⟩ := p
      rw [ha] at h; simp only at h
      cases hb : stepC sys B s (apply sys.L m da) with
      | error x => rw [hb] at h; cases h
      | ok q =>
        obtain ⟨yb, db⟩ := q
        rw [hb] at h; cases h
        simp only [writesC]
        rcases (dom_override da db c).1 hc with hc | hc
        · exact List.mem_append_left _ (stepC_cells hE A ha c hc)
        · exact List.mem_append_right _ (stepC_cells hE B hb c hc)

/-- **P3 for compositions.** If `A` writes nothing `B` reads or writes,
`seq A B ≡ par A B`. -/
theorem p3C {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (hE : sys.EntryLoc)
    {Y Z : Type} (A : CT Y) (B : CT Z) (hB : SoundC sys B) (h : NI sys A B) (s : S) (m : M) :
    stepC sys (.seq A B) s m = stepC sys (.par A B) s m := by
  unfold NI at h
  cases hr : readsC B with
  | unbounded => rw [hr] at h; simp [FP.union, FP.Disjoint] at h
  | within rb =>
    rw [hr] at h
    simp only [FP.union, FP.Disjoint, List.mem_append, not_or] at h
    simp only [stepC]
    cases ha : stepC sys A s m with
    | error x => rfl
    | ok p =>
      obtain ⟨ya, da⟩ := p
      simp only
      have hcells := stepC_cells sys hE A ha
      have hagree : Agree sys (readsC B) (apply sys.L m da) m := by
        rw [hr]
        intro c hc
        subst hs
        rw [get_apply hL]
        have : c ∉ dom da := fun hd => (h _ (hcells c hd)).1 hc
        rw [lookup_eq_none.mpr this]
        rfl
      rw [stepC_agree sys hL hs B hB s _ _ hagree]
      cases hb : stepC sys B s m with
      | error x => rfl
      | ok q =>
        obtain ⟨yb, db⟩ := q
        simp only
        rw [d4]
        intro c hc hc'
        exact (h _ (hcells c hc')).2 (stepC_cells sys hE B hb c hc)

/-! ## P4 -/

/-- `Stateful.of_pure`: a decision that reads no memory, and transitions that
write nothing. -/
def ofPure {Y : Type} (f : S → Except E Y) (obs : Y → O) : Atom S O M Cell Loc V Key E Y :=
  { decide := fun s _ => f s, decideReads := .within [], obs := obs, tr := .all [], ev := .all [] }

theorem delta_nil_all (env : Env S M O) : delta sys (.all ([] : List Tx)) env = .ok [] := rfl

/-- **P4 (footprints).** `of_pure p` has `R = W = ∅`. -/
theorem p4_footprint {Y : Type} (f : S → Except E Y) (obs : Y → O) :
    readsC (Comp.atom (ofPure (M := M) (Cell := Cell) (Loc := Loc) (V := V) (Key := Key) f obs)) =
        .within [] ∧
      writesC sys (Comp.atom (ofPure (M := M) (Cell := Cell) (Loc := Loc) (V := V) (Key := Key) f obs)) =
        [] := by
  exact ⟨rfl, rfl⟩

/-- **P4.** In `par` with `B`, `of_pure p` outputs `⟦p⟧`, and the proposed
memory is `B`'s (≡). -/
theorem p4 {Y Z : Type} (f : S → Except E Y) (obs : Y → O) (B : CT Z) (s : S) (m : M) :
    stepC sys (.par (.atom (ofPure f obs)) B) s m =
      match f s with
      | .error x => .error (.eval x)
      | .ok y =>
        match stepC sys B s m with
        | .error x => .error x
        | .ok (yb, d) => .ok ((y, yb), d) := by
  simp only [stepC, step, ofPure]
  cases f s with
  | error x => rfl
  | ok y =>
    simp only [delta_nil_all]
    cases stepC sys B s m with
    | error x => rfl
    | ok q => obtain ⟨yb, d⟩ := q; simp [d1_union_left]

/-! ## P5 -/

/-- **P5 (rejection is not failure).** If the decision transition is
`when accepted T'` and the decision rejects, the step succeeds and proposes
no change. -/
theorem p5 {Y : Type} (A : Component S O M Cell Loc V Key E Y) (acc : O → Bool) (r : FP Loc)
    (T' : Tx) (ht : A.tr = .when ⟨fun env => .ok (acc env.o), r⟩ T') {s : S} {m : M} {y : Y}
    (hd : A.decide s m = .ok y) (hrej : acc (A.obs y) = false) :
    step sys A s m = .ok (y, []) := by
  simp only [step, hd, ht, delta]
  simp [hrej]

/-! ## P6 -/

/-- `step` then `react`: the decision and the memory after committing both. -/
def stepThenReact {Y : Type} (a : Atom S O M Cell Loc V Key E Y) (s : S) (oe : O) (m : M) :
    Except (TErr E Cell) (Y × M) :=
  match step sys a.toComponent s m with
  | .error x => .error x
  | .ok (y, dT) =>
    match delta sys a.ev ⟨s, apply sys.L m dT, oe⟩ with
    | .error x => .error x
    | .ok dE => .ok (y, apply sys.L (apply sys.L m dT) dE)

/-- `react` then `step`. -/
def reactThenStep {Y : Type} (a : Atom S O M Cell Loc V Key E Y) (s : S) (oe : O) (m : M) :
    Except (TErr E Cell) (Y × M) :=
  match delta sys a.ev ⟨s, m, oe⟩ with
  | .error x => .error x
  | .ok dE =>
    match step sys a.toComponent s (apply sys.L m dE) with
    | .error x => .error x
    | .ok (y, dT) => .ok (y, apply sys.L (apply sys.L m dE) dT)

/-- Writes to disjoint cells commute, as observed by `get`. -/
theorem apply_comm {L : Lens M Cell V} (hL : LensLaws L) (m : M) (d₁ d₂ : Delta Cell V)
    (h : ∀ c ∈ dom d₂, c ∉ dom d₁) (c : Cell) :
    L.get (apply L (apply L m d₁) d₂) c = L.get (apply L (apply L m d₂) d₁) c := by
  rw [get_apply hL, get_apply hL, get_apply hL, get_apply hL]
  by_cases h1 : c ∈ dom d₁
  · have h2 : c ∉ dom d₂ := fun h2 => h c h2 h1
    rw [lookup_eq_none.mpr h2]
    simp only [Option.getD_none]
  · rw [lookup_eq_none.mpr h1]
    simp only [Option.getD_none]

/-- Memories that agree off a delta's cells. -/
theorem agree_apply_off {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (m : M)
    (d : Delta Cell V) (ls : List Loc) (h : ∀ c ∈ dom d, sys.loc c ∉ ls) :
    Agree sys (.within ls) (apply sys.L m d) m := by
  intro c hc
  subst hs
  rw [get_apply hL]
  have : c ∉ dom d := fun hd => h c hd hc
  rw [lookup_eq_none.mpr this]
  rfl

/-- **P6.** `step` then `react` ≈s `react` then `step`, when the event
transition writes nothing the step reads or writes, and the decision
transition writes nothing the event transition reads. Where both succeed,
the decisions are equal and the memories agree on every cell. -/
theorem p6 {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (hE : sys.EntryLoc) {Y : Type}
    (a : Atom S O M Cell Loc V Key E Y) (hA : a.toComponent.Sound sys) (hEv : AllSound sys a.ev)
    (h1 : FP.Disjoint (.within (writes sys a.ev))
      ((a.decideReads.union (reads a.tr)).union (.within (writes sys a.tr))))
    (h2 : FP.Disjoint (.within (writes sys a.tr)) (reads a.ev)) (s : S) (oe : O) (m : M) :
    ((∃ v, stepThenReact sys a s oe m = .ok v) ↔ (∃ v, reactThenStep sys a s oe m = .ok v)) ∧
      ∀ y n y' n', stepThenReact sys a s oe m = .ok (y, n) →
        reactThenStep sys a s oe m = .ok (y', n') → y = y' ∧ ∀ c, sys.L.get n c = sys.L.get n' c := by
  -- Footprints are bounded on the relevant sides.
  cases hdr : a.decideReads with
  | unbounded => rw [hdr] at h1; simp [FP.union, FP.Disjoint] at h1
  | within rd =>
  cases htr : reads a.tr with
  | unbounded => rw [hdr, htr] at h1; simp [FP.union, FP.Disjoint] at h1
  | within rt =>
  cases her : reads a.ev with
  | unbounded => rw [her] at h2; simp [FP.Disjoint] at h2
  | within re =>
  rw [hdr, htr] at h1
  rw [her] at h2
  simp only [FP.union, FP.Disjoint, List.mem_append, not_or] at h1 h2
  -- The event delta does not depend on the decision transition's writes.
  have hev : ∀ dT, (∀ c ∈ dom dT, sys.loc c ∈ writes sys a.tr) →
      delta sys a.ev ⟨s, apply sys.L m dT, oe⟩ = delta sys a.ev ⟨s, m, oe⟩ := by
    intro dT hT
    apply l1 sys hL hs a.ev hEv
    rw [her]
    exact agree_apply_off sys hL hs m dT re (fun c hc hre => h2 _ (hT c hc) hre)
  -- The step does not depend on the event transition's writes.
  have hst : ∀ dE, (∀ c ∈ dom dE, sys.loc c ∈ writes sys a.ev) →
      step sys a.toComponent s (apply sys.L m dE) = step sys a.toComponent s m := by
    intro dE hEc
    simp only [step]
    have hD : Agree sys a.decideReads (apply sys.L m dE) m := by
      rw [hdr]
      exact agree_apply_off sys hL hs m dE rd (fun c hc hrd => (h1 _ (hEc c hc)).1.1 hrd)
    have hT : Agree sys (reads a.tr) (apply sys.L m dE) m := by
      rw [htr]
      exact agree_apply_off sys hL hs m dE rt (fun c hc hrt => (h1 _ (hEc c hc)).1.2 hrt)
    rw [hA.1 s _ m hD]
    cases a.decide s m with
    | error x => rfl
    | ok y =>
      simp only
      rw [l1 sys hL hs a.tr hA.2 s _ _ m hT]
  unfold stepThenReact reactThenStep
  cases hsm : step sys a.toComponent s m with
  | error x =>
    simp only
    cases hem : delta sys a.ev ⟨s, m, oe⟩ with
    | error z => exact ⟨by simp, by simp⟩
    | ok dE =>
      simp only
      rw [hst dE (fun c hc => l2 sys hE a.ev _ _ hem c hc), hsm]
      exact ⟨by simp, by simp⟩
  | ok p =>
    obtain ⟨y, dT⟩ := p
    simp only
    have hTc := step_cells sys hE a.toComponent hsm
    rw [hev dT hTc]
    cases hem : delta sys a.ev ⟨s, m, oe⟩ with
    | error z => exact ⟨by simp, by simp⟩
    | ok dE =>
      simp only
      rw [hst dE (fun c hc => l2 sys hE a.ev _ _ hem c hc), hsm]
      refine ⟨by simp, ?_⟩
      intro y1 n1 y2 n2 r1 r2
      cases r1; cases r2
      refine ⟨rfl, fun c => ?_⟩
      subst hs
      apply apply_comm hL
      intro c' hcE hcT
      exact (h1 _ (l2 sys hE a.ev _ _ hem c' hcE)).2 (hTc c' hcT)

/-! ## P7 -/

theorem seqToPar_foot : ∀ {Y : Type} (A : CT Y),
    readsC (seqToPar sys A) = readsC A ∧ writesC sys (seqToPar sys A) = writesC sys A ∧
      (SoundC sys (seqToPar sys A) ↔ SoundC sys A)
  | _, .atom a => ⟨rfl, rfl, Iff.rfl⟩
  | _, .par A B => by
    obtain ⟨a1, a2, a3⟩ := seqToPar_foot A
    obtain ⟨b1, b2, b3⟩ := seqToPar_foot B
    simp [seqToPar, readsC, writesC, SoundC, a1, a2, b1, b2, a3, b3]
  | _, .seq A B => by
    obtain ⟨a1, a2, a3⟩ := seqToPar_foot A
    obtain ⟨b1, b2, b3⟩ := seqToPar_foot B
    simp only [seqToPar]
    split_ifs <;> simp [readsC, writesC, SoundC, a1, a2, b1, b2, a3, b3]

/-- **P7.** `Compose.seq_to_par c ≡ c`: the rewrite applies P3 only where its
condition holds, and `≡` is a congruence for `seq` and `par`. -/
theorem p7 {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (hE : sys.EntryLoc) :
    ∀ {Y : Type} (A : CT Y), SoundC sys A → ∀ (s : S) (m : M),
      stepC sys (seqToPar sys A) s m = stepC sys A s m
  | _, .atom a, _, s, m => rfl
  | _, .par A B, h, s, m => by
    simp only [seqToPar, stepC, p7 hL hs hE A h.1 s m, p7 hL hs hE B h.2 s m]
  | _, .seq A B, h, s, m => by
    have ihA := p7 hL hs hE A h.1
    have ihB := p7 hL hs hE B h.2
    have hseq : stepC sys (.seq (seqToPar sys A) (seqToPar sys B)) s m = stepC sys (.seq A B) s m := by
      simp only [stepC, ihA s m]
      cases stepC sys A s m with
      | error x => rfl
      | ok p => obtain ⟨ya, da⟩ := p; simp only [ihB]
    simp only [seqToPar]
    split_ifs with hni
    · rw [← p3C sys hL hs hE _ _ ((seqToPar_foot sys B).2.2.2 h.2)
        ((FP.disjointB_iff _ _).1 hni) s m]
      exact hseq
    · exact hseq

end PolicyAlgebra
