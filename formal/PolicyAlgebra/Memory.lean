import Mathlib.Data.List.Basic
import Mathlib.Tactic.Common

/-!
# M1 · Memory cells and deltas

Model of `lib/cell.ml` (cells, locations, footprints), `lib/memory.ml` (the
adapter's memory, observed through declared cells) and the delta part of
`lib/transition.ml` (`union`, `override`, `commit`). Specification:
`docs/stateful-semantics.md` §1.

* Cells and locations are abstract types with decidable equality and a map
  `loc : Cell → Loc` (`Cell.location_of`). Cell identity in OCaml is
  structural (`Cell.equal`), which is what `DecidableEq` models.
* Memory `M` is the adapter's type. It is observed through `get` and changed
  through `set`; the lens laws (Assumption **A1**) are hypotheses
  (`LensLaws`), never axioms.
* A delta is the list of its writes, in write order (`'m delta`). OCaml keeps
  a closure `commit` per write; it is `fun m -> set m cell v` for the write's
  cell and value, so a write is modelled as the pair `(cell, value)`.
-/

-- Theorems carry the section's decidability instances whether or not a
-- proof uses them; that is intended.
set_option linter.unusedSectionVars false

namespace PolicyAlgebra


variable {M Cell V : Type}

/-- The adapter's memory, observed through declared cells. -/
structure Lens (M Cell V : Type) where
  get : M → Cell → V
  set : M → Cell → V → M

/-- **A1** (Assumption): the lens laws, as equalities of memories. The
documentation's form ("writes to distinct cells commute", "the last write
wins") is `set_comm` and `set_set`. -/
structure LensLaws [DecidableEq Cell] (L : Lens M Cell V) : Prop where
  get_set : ∀ m c v, L.get (L.set m c v) c = v
  get_set_other : ∀ m c c' v, c ≠ c' → L.get (L.set m c v) c' = L.get m c'
  set_set : ∀ m c v v', L.set (L.set m c v) c v' = L.set m c v'
  set_comm : ∀ m c c' v v', c ≠ c' → L.set (L.set m c v) c' v' = L.set (L.set m c' v') c v

/-- A delta: the writes in order. -/
abbrev Delta (Cell V : Type) := List (Cell × V)

namespace Delta

variable [DecidableEq Cell]

/-- The cells a delta writes. -/
def dom (d : Delta Cell V) : List Cell := d.map Prod.fst

/-- `m ⊕ δ` (`Transition.commit`): apply every write in order. -/
def apply (L : Lens M Cell V) (m : M) (d : Delta Cell V) : M :=
  d.foldl (fun m w => L.set m w.1 w.2) m

/-- `δ₁ ⊎ δ₂` (`Transition.union`): defined iff the domains are disjoint;
otherwise the first cell of `δ₂` already in `δ₁` is reported. -/
def union (d₁ d₂ : Delta Cell V) : Except Cell (Delta Cell V) :=
  match d₂.find? (fun w => decide (w.1 ∈ dom d₁)) with
  | some w => .error w.1
  | none => .ok (d₁ ++ d₂)

/-- `δ₁ ▷ δ₂` (`Transition.override`). -/
def override (d₁ d₂ : Delta Cell V) : Delta Cell V :=
  d₁.filter (fun w => decide (w.1 ∉ dom d₂)) ++ d₂

/-- The value a delta gives a cell: its last write, if any. -/
def lookup (d : Delta Cell V) (c : Cell) : Option V :=
  (d.reverse.find? (fun w => decide (w.1 = c))).map Prod.snd

/-- Two deltas are equivalent when they give every cell the same final
value (they are then indistinguishable to `apply`, `equiv_apply`). -/
def Equiv (d₁ d₂ : Delta Cell V) : Prop := ∀ c, lookup d₁ c = lookup d₂ c

theorem apply_nil (L : Lens M Cell V) (m : M) : apply L m [] = m := rfl

theorem apply_cons (L : Lens M Cell V) (m : M) (w : Cell × V) (d : Delta Cell V) :
    apply L m (w :: d) = apply L (L.set m w.1 w.2) d := rfl

theorem apply_append (L : Lens M Cell V) (m : M) (d₁ d₂ : Delta Cell V) :
    apply L m (d₁ ++ d₂) = apply L (apply L m d₁) d₂ := by
  simp [apply, List.foldl_append]

theorem mem_dom {d : Delta Cell V} {c : Cell} : c ∈ dom d ↔ ∃ v, (c, v) ∈ d := by
  simp [dom]

theorem lookup_cons (w : Cell × V) (d : Delta Cell V) (c : Cell) :
    lookup (w :: d) c = (lookup d c).or (if w.1 = c then some w.2 else none) := by
  unfold lookup
  simp only [List.reverse_cons, List.find?_append]
  cases h : List.find? (fun w => decide (w.1 = c)) d.reverse with
  | some x => simp
  | none =>
    by_cases hc : w.1 = c <;> simp [hc, List.find?]

theorem lookup_eq_none {d : Delta Cell V} {c : Cell} : lookup d c = none ↔ c ∉ dom d := by
  induction d with
  | nil => simp [lookup, dom]
  | cons w d ih =>
    rw [lookup_cons]
    by_cases hc : w.1 = c
    · simp [hc, dom, Option.or]
      cases lookup d c <;> simp
    · simp only [hc, ite_false, Option.or_none, ih, dom, List.map_cons, List.mem_cons]
      constructor
      · intro h h'; rcases h' with h' | h'
        · exact hc h'.symm
        · exact h h'
      · intro h h'; exact h (Or.inr h')

/-- Reading a cell after `m ⊕ δ`: the delta's last write, or the old value. -/
theorem get_apply {L : Lens M Cell V} (hL : LensLaws L) (m : M) (d : Delta Cell V) (c : Cell) :
    L.get (apply L m d) c = (lookup d c).getD (L.get m c) := by
  induction d generalizing m with
  | nil => simp [apply, lookup]
  | cons w d ih =>
    rw [apply_cons, ih, lookup_cons]
    cases h : lookup d c with
    | some v => simp
    | none =>
      by_cases hc : w.1 = c
      · subst hc; simp [hL.get_set]
      · simp [hc, hL.get_set_other _ _ _ _ hc]

/-- A write that a later write to the same cell overrides has no effect. -/
theorem apply_set_shadowed {L : Lens M Cell V} (hL : LensLaws L) (m : M) (c : Cell) (v : V)
    (d : Delta Cell V) (h : c ∈ dom d) : apply L (L.set m c v) d = apply L m d := by
  induction d generalizing m with
  | nil => simp [dom] at h
  | cons w d ih =>
    rw [apply_cons, apply_cons]
    by_cases hc : c = w.1
    · subst hc; rw [hL.set_set]
    · rw [hL.set_comm _ _ _ _ _ hc]
      apply ih
      simp only [dom, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h hc
      · exact h

theorem apply_filter_shadowed {L : Lens M Cell V} (hL : LensLaws L) (m : M)
    (d₁ d₂ : Delta Cell V) :
    apply L m (d₁.filter (fun w => decide (w.1 ∉ dom d₂)) ++ d₂) = apply L m (d₁ ++ d₂) := by
  induction d₁ generalizing m with
  | nil => rfl
  | cons w d ih =>
    by_cases hw : w.1 ∈ dom d₂
    · simp only [List.filter_cons, hw, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false, List.cons_append]
      rw [ih, apply_cons, apply_set_shadowed hL]
      simp only [dom, List.map_append, List.mem_append]
      exact Or.inr hw
    · simp only [List.filter_cons, hw, not_false_eq_true, decide_true, ite_true,
        List.cons_append, apply_cons]
      exact ih _

/-! ## The delta laws D1–D5 -/

/-- **D1.** `∅` is a unit for `⊎` and `▷`. -/
theorem d1_union_left (d : Delta Cell V) : union [] d = .ok d := by
  unfold union
  have : d.find? (fun w => decide (w.1 ∈ dom ([] : Delta Cell V))) = none := by
    simp [dom]
  simp [this]

theorem d1_union_right (d : Delta Cell V) : union d [] = .ok d := by
  simp [union]

theorem d1_override_left (d : Delta Cell V) : override [] d = d := by simp [override]

theorem d1_override_right (d : Delta Cell V) : override d [] = d := by
  simp [override, dom]

theorem dom_override (d₁ d₂ : Delta Cell V) (c : Cell) :
    c ∈ dom (override d₁ d₂) ↔ c ∈ dom d₁ ∨ c ∈ dom d₂ := by
  simp only [override, dom, List.map_append, List.mem_append]
  constructor
  · rintro (h | h)
    · left
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨w, (List.mem_filter.mp hw).1, rfl⟩
    · exact Or.inr h
  · rintro (h | h)
    · by_cases h2 : c ∈ List.map Prod.fst d₂
      · exact Or.inr h2
      · left
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true h2⟩, rfl⟩
    · exact Or.inr h

theorem find?_congr' {α : Type} {p q : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x (List.mem_cons_self ..)]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **D2.** `▷` is associative (as lists, hence exactly). -/
theorem d2 (d₁ d₂ d₃ : Delta Cell V) :
    override (override d₁ d₂) d₃ = override d₁ (override d₂ d₃) := by
  unfold override
  rw [List.filter_append, List.filter_filter, List.append_assoc]
  congr 1
  apply List.filter_congr
  intro w _
  have := dom_override d₂ d₃ w.1
  unfold override at this
  simp only [this]
  by_cases h2 : w.1 ∈ dom d₂ <;> by_cases h3 : w.1 ∈ dom d₃ <;> simp [h2, h3]

theorem union_ok_iff (d₁ d₂ d : Delta Cell V) :
    union d₁ d₂ = .ok d ↔ (∀ c ∈ dom d₂, c ∉ dom d₁) ∧ d = d₁ ++ d₂ := by
  unfold union
  cases h : d₂.find? (fun w => decide (w.1 ∈ dom d₁)) with
  | some w =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall
    have := List.find?_some h
    have hw := List.mem_of_find?_eq_some h
    simp only [decide_eq_true_eq] at this
    exact absurd this (hall w.1 (by simp [dom]; exact ⟨w.2, hw⟩))
  | none =>
    simp only [Except.ok.injEq]
    rw [List.find?_eq_none] at h
    constructor
    · intro e; refine ⟨?_, e.symm⟩
      intro c hc
      obtain ⟨v, hv⟩ := mem_dom.mp hc
      simpa using h _ hv
    · rintro ⟨-, rfl⟩; rfl

/-- **D3** (associativity of `⊎` where defined). -/
theorem d3_assoc (d₁ d₂ d₃ d₁₂ d₂₃ : Delta Cell V) (h₁₂ : union d₁ d₂ = .ok d₁₂)
    (h₂₃ : union d₂ d₃ = .ok d₂₃) :
    (union d₁₂ d₃ = union d₁ d₂₃) := by
  rw [union_ok_iff] at h₁₂ h₂₃
  obtain ⟨hd12, rfl⟩ := h₁₂
  obtain ⟨hd23, rfl⟩ := h₂₃
  unfold union
  have hf : ∀ c, c ∈ dom (d₁ ++ d₂) ↔ c ∈ dom d₁ ∨ c ∈ dom d₂ := by
    intro c; simp [dom]
  -- The first conflict of d₃ with d₁ ++ d₂ is a conflict of d₂ ++ d₃ with d₁ (or with d₂,
  -- excluded by h₂₃), so the two searches agree.
  have key : (d₃.find? fun w => decide (w.1 ∈ dom (d₁ ++ d₂))) =
      ((d₂ ++ d₃).find? fun w => decide (w.1 ∈ dom d₁)) := by
    rw [List.find?_append]
    have : d₂.find? (fun w => decide (w.1 ∈ dom d₁)) = none := by
      rw [List.find?_eq_none]
      intro w hw
      simpa using hd12 w.1 (mem_dom.mpr ⟨w.2, hw⟩)
    rw [this, Option.none_or]
    apply find?_congr'
    intro w hw
    have : w.1 ∉ dom d₂ := hd23 w.1 (mem_dom.mpr ⟨w.2, hw⟩)
    simp [hf, this]
  rw [key, List.append_assoc]

/-- **D3** (commutativity of `⊎` where defined: same definedness, equivalent
result). Which conflict is reported depends on the order. -/
theorem d3_comm (d₁ d₂ d : Delta Cell V) (h : union d₁ d₂ = .ok d) :
    ∃ d', union d₂ d₁ = .ok d' ∧ Equiv d d' := by
  rw [union_ok_iff] at h
  obtain ⟨hdis, rfl⟩ := h
  refine ⟨d₂ ++ d₁, ?_, ?_⟩
  · rw [union_ok_iff]
    refine ⟨?_, rfl⟩
    intro c hc hc'
    exact hdis c hc' hc
  · intro c
    unfold lookup
    simp only [List.reverse_append, List.find?_append]
    cases h1 : d₁.reverse.find? (fun w => decide (w.1 = c)) <;>
    cases h2 : d₂.reverse.find? (fun w => decide (w.1 = c)) <;> simp
    rename_i w₁ w₂
    have e1 := List.find?_some h1
    have e2 := List.find?_some h2
    simp only [decide_eq_true_eq] at e1 e2
    have m1 := List.mem_reverse.mp (List.mem_of_find?_eq_some h1)
    have m2 := List.mem_reverse.mp (List.mem_of_find?_eq_some h2)
    exact absurd (mem_dom.mpr ⟨w₁.2, e1 ▸ m1⟩) (hdis c (mem_dom.mpr ⟨w₂.2, e2 ▸ m2⟩))

/-- **D4.** On disjoint domains, union is override. -/
theorem d4 (d₁ d₂ : Delta Cell V) (h : ∀ c ∈ dom d₂, c ∉ dom d₁) :
    union d₁ d₂ = .ok (override d₁ d₂) := by
  rw [union_ok_iff]
  refine ⟨h, ?_⟩
  unfold override
  congr 1
  refine List.filter_eq_self.mpr ?_
  intro w hw
  simp only [decide_eq_true_eq]
  intro h'
  exact h w.1 h' (mem_dom.mpr ⟨w.2, hw⟩)

/-- **D5.** `m ⊕ (δ₁ ▷ δ₂) = (m ⊕ δ₁) ⊕ δ₂`, as an equality of memories under A1. -/
theorem d5 {L : Lens M Cell V} (hL : LensLaws L) (m : M) (d₁ d₂ : Delta Cell V) :
    apply L m (override d₁ d₂) = apply L (apply L m d₁) d₂ := by
  unfold override
  rw [apply_filter_shadowed hL, apply_append]

/-- Equivalent deltas have the same effect, as observed by `get`. -/
theorem equiv_apply {L : Lens M Cell V} (hL : LensLaws L) {d₁ d₂ : Delta Cell V}
    (h : Equiv d₁ d₂) (m : M) (c : Cell) :
    L.get (apply L m d₁) c = L.get (apply L m d₂) c := by
  rw [get_apply hL, get_apply hL, h c]

theorem Equiv.refl (d : Delta Cell V) : Equiv d d := fun _ => rfl

end Delta

end PolicyAlgebra
