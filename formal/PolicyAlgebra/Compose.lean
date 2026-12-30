import PolicyAlgebra.TransitionLaws

/-!
# M1 · Composition and non-interference (P3)

Model of `lib/stateful.ml` (`step`) and `lib/compose.ml` (`par`, `seq`,
`non_interfering`). Specification: `docs/stateful-semantics.md` §3 and law P3.

A component is a decision (a reader over snapshot and memory, with its read
footprint), a summarizer from decisions to outcomes, and a decision
transition. The event transition (`react`) composes the same way and is not
modelled separately.
-/

namespace PolicyAlgebra

open Delta

variable {S O M Cell Loc V Key E : Type} [DecidableEq Cell] [DecidableEq Loc]
variable (sys : Sys M Cell Loc V Key O)

/-- A stateful component with decisions of type `Y`. -/
structure Component (S O M Cell Loc V Key E Y : Type) where
  decide : S → M → Except E Y
  decideReads : FP Loc
  obs : Y → O
  tr : Tr S M O E Cell Loc V Key

/-- **A2** for a component. -/
def Component.Sound {Y : Type} (A : Component S O M Cell Loc V Key E Y) : Prop :=
  (∀ s m m', Agree sys A.decideReads m m' → A.decide s m = A.decide s m') ∧ AllSound sys A.tr

/-- `R(A) = R(D) ∪ R(T)`. -/
def Component.reads {Y : Type} (A : Component S O M Cell Loc V Key E Y) : FP Loc :=
  A.decideReads.union (PolicyAlgebra.reads A.tr)

/-- `step_A(s, m) = (y, ⟦T⟧(s, m, obs y))`. -/
def step {Y : Type} (A : Component S O M Cell Loc V Key E Y) (s : S) (m : M) :
    Except (TErr E Cell) (Y × Delta Cell V) :=
  match A.decide s m with
  | .error x => .error (.eval x)
  | .ok y =>
    match delta sys A.tr ⟨s, m, A.obs y⟩ with
    | .error x => .error x
    | .ok d => .ok (y, d)

/-- `par A B`: both read the same memory; the deltas are unioned. -/
def stepPar {Y Z : Type} (A : Component S O M Cell Loc V Key E Y)
    (B : Component S O M Cell Loc V Key E Z) (s : S) (m : M) :
    Except (TErr E Cell) ((Y × Z) × Delta Cell V) :=
  match step sys A s m with
  | .error x => .error x
  | .ok (ya, da) =>
    match step sys B s m with
    | .error x => .error x
    | .ok (yb, db) =>
      match union da db with
      | .error c => .error (.conflict c)
      | .ok d => .ok ((ya, yb), d)

/-- `seq A B`: `B` reads the memory as `A` proposes it; `B` overrides. -/
def stepSeq {Y Z : Type} (A : Component S O M Cell Loc V Key E Y)
    (B : Component S O M Cell Loc V Key E Z) (s : S) (m : M) :
    Except (TErr E Cell) ((Y × Z) × Delta Cell V) :=
  match step sys A s m with
  | .error x => .error x
  | .ok (ya, da) =>
    match step sys B s (apply sys.L m da) with
    | .error x => .error x
    | .ok (yb, db) => .ok ((ya, yb), override da db)

/-- `Compose.non_interfering A B`: `disjoint(W(A), R(B) ∪ W(B))`. -/
def NonInterferingC {Y Z : Type} (A : Component S O M Cell Loc V Key E Y)
    (B : Component S O M Cell Loc V Key E Z) : Prop :=
  FP.Disjoint (.within (writes sys A.tr)) (B.reads.union (.within (writes sys B.tr)))

theorem step_cells (hE : sys.EntryLoc) {Y : Type} (A : Component S O M Cell Loc V Key E Y)
    {s : S} {m : M} {y : Y} {d : Delta Cell V} (h : step sys A s m = .ok (y, d)) :
    ∀ c ∈ dom d, sys.loc c ∈ writes sys A.tr := by
  unfold step at h
  cases hd : A.decide s m with
  | error x => simp [hd] at h
  | ok y' =>
    cases ht : delta sys A.tr ⟨s, m, A.obs y'⟩ with
    | error x => simp [hd, ht] at h
    | ok d' =>
      simp [hd, ht] at h
      obtain ⟨-, rfl⟩ := h
      exact l2 sys hE A.tr _ _ ht

/-- **P3 (non-interference).** If `A` writes nothing that `B` reads or writes,
running them in sequence is running them in parallel, errors included (≡). -/
theorem p3 {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (hE : sys.EntryLoc)
    {Y Z : Type} (A : Component S O M Cell Loc V Key E Y) (B : Component S O M Cell Loc V Key E Z)
    (hB : B.Sound sys) (h : NonInterferingC sys A B) (s : S) (m : M) :
    stepSeq sys A B s m = stepPar sys A B s m := by
  unfold NonInterferingC Component.reads at h
  cases hdr : B.decideReads with
  | unbounded => rw [hdr] at h; simp [FP.union, FP.Disjoint] at h
  | within rd =>
    cases htr : PolicyAlgebra.reads B.tr with
    | unbounded => rw [hdr, htr] at h; simp [FP.union, FP.Disjoint] at h
    | within rt =>
      rw [hdr, htr] at h
      simp only [FP.union, FP.Disjoint, List.mem_append, not_or] at h
      unfold stepSeq stepPar
      cases ha : step sys A s m with
      | error x => rfl
      | ok p =>
        obtain ⟨ya, da⟩ := p
        simp only
        have hcells := step_cells sys hE A ha
        -- B's memory reads see no cell A wrote.
        have agreeOn : ∀ (ls : List Loc), (∀ l ∈ ls, ∀ c ∈ dom da, sys.loc c ≠ l) →
            Agree sys (.within ls) (apply sys.L m da) m := by
          intro ls hls c hc
          subst hs
          rw [get_apply hL]
          have : c ∉ dom da := fun hd => hls _ hc c hd rfl
          rw [lookup_eq_none.mpr this]
          rfl
        have hD : B.decide s (apply sys.L m da) = B.decide s m := by
          apply hB.1
          rw [hdr]
          apply agreeOn
          intro l hl c hc e
          exact (h _ (hcells c hc)).1.1 (e ▸ hl)
        have hT : ∀ y, delta sys B.tr ⟨s, apply sys.L m da, B.obs y⟩ =
            delta sys B.tr ⟨s, m, B.obs y⟩ := by
          intro y
          apply l1 sys hL hs B.tr hB.2
          rw [htr]
          apply agreeOn
          intro l hl c hc e
          exact (h _ (hcells c hc)).1.2 (e ▸ hl)
        unfold step
        rw [hD]
        cases hdb : B.decide s m with
        | error x => rfl
        | ok yb =>
          simp only
          rw [hT]
          cases hdt : delta sys B.tr ⟨s, m, B.obs yb⟩ with
          | error x => rfl
          | ok db =>
            simp only
            rw [d4]
            intro c hc hc'
            exact (h _ (hcells c hc')).2 (l2 sys hE B.tr _ _ hdt c hc)

end PolicyAlgebra
