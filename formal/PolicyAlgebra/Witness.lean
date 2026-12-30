import PolicyAlgebra.PolicyAnalysis

/-!
# M4 · Witness correctness V2

`Analysis.search` reports `Proven_unsafe` only with a witness: values for
the features a site and its path conditions read, chosen from the site
environment's facts, under which the path conditions hold and the site's
evaluation fails (or its value fails the site's post-check, such as a
negative budget). V2 says such a report is a real failure of an admissible
input:

* **Environments only refine** (`assume_le`, `walk_le`): every environment
  the analysis produces is below the one it started from, so below
  `top_env(contracts)`.
* **Witness values are admissible** (`ov_admissible`): a witness whose
  values lie in the facts of an environment below `top_env`, completed by
  any admissible valuation for the features it does not mention, is
  admissible.
* **V2** (`v2`): the completed valuation is admissible, makes every path
  condition take the recorded value, and makes the site fail the same way.

What is not modelled: how `search` picks candidate values (a heuristic
enumeration with a budget; it is not complete, and nothing here claims it
is). V2 concerns any witness that passes the re-evaluation `search`
performs. In OCaml the features a witness does not mention read as missing;
they are never read by the site or its conditions (`search` lists every
dependency), so completing them from an admissible valuation changes
nothing the evaluation sees. That step is argued, not proved (Sketch); its
Test is AN-W, which replays each witness.

Specification: `docs/analysis.md` §6 (V2).
-/

set_option linter.unusedSectionVars false

namespace PolicyAlgebra

open Ival

/-! ## Refinement order on environments -/

theorem subset_refl : ∀ a : Ival, subset a a
  | bot => trivial
  | I _ _ => ⟨le_rfl, le_rfl⟩

theorem subset_trans : ∀ {a b c : Ival}, subset a b → subset b c → subset a c
  | bot, _, _, _, _ => trivial
  | I _ _, bot, _, h, _ => h.elim
  | I _ _, I _ _, bot, _, h => h.elim
  | I _ _, I _ _, I _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨le_trans h3 h1, le_trans h2 h4⟩

theorem mem_of_subset : ∀ {a b : Ival} {v : ℤ}, subset a b → mem v a → mem v b
  | bot, _, _, _, h => h.elim
  | I _ _, bot, _, h, _ => h.elim
  | I _ _, I _ _, _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨le_trans h1 h3, le_trans h4 h2⟩

theorem meet_subset_left : ∀ a b : Ival, subset (meet a b) a
  | bot, _ => trivial
  | I _ _, bot => trivial
  | I a b, I c d => by
    simp only [meet, ofWide]
    split_ifs
    · exact ⟨le_max_left _ _, min_le_left _ _⟩
    · trivial

theorem join_subset : ∀ {a b c : Ival}, subset a c → subset b c → subset (join a b) c
  | bot, _, _, _, h => h
  | I _ _, bot, _, h, _ => h
  | I _ _, I _ _, bot, h, _ => h.elim
  | I _ _, I _ _, I _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨le_min h1 h3, max_le h2 h4⟩

/-- `x` is at least as precise as `y`. -/
def FactLe (x y : Fact) : Prop := subset x.range y.range ∧ (x.missing = true → y.missing = true)

/-- `E` refines `G` (`none`, unreachable, refines everything). -/
def EnvLe : AEnv → AEnv → Prop
  | none, _ => True
  | some _, none => False
  | some F, some G => ∀ k, FactLe (F k) (G k)

theorem factLe_refl (x : Fact) : FactLe x x := ⟨subset_refl _, id⟩

theorem factLe_trans {x y z : Fact} (h1 : FactLe x y) (h2 : FactLe y z) : FactLe x z :=
  ⟨subset_trans h1.1 h2.1, fun h => h2.2 (h1.2 h)⟩

theorem envLe_refl : ∀ E : AEnv, EnvLe E E
  | none => trivial
  | some _ => fun _ => factLe_refl _

theorem envLe_trans : ∀ {A B C : AEnv}, EnvLe A B → EnvLe B C → EnvLe A C
  | none, _, _, _, _ => trivial
  | some _, none, _, h, _ => h.elim
  | some _, some _, none, _, h => h.elim
  | some _, some _, some _, h1, h2 => fun k => factLe_trans (h1 k) (h2 k)

theorem joinEnv_le : ∀ {A B G : AEnv}, EnvLe A G → EnvLe B G → EnvLe (joinEnv A B) G
  | none, B, G, _, h => by cases B <;> exact h
  | some F, none, G, h, _ => h
  | some F, some F', none, h, _ => h.elim
  | some F, some F', some G, h1, h2 => fun k =>
    ⟨join_subset (h1 k).1 (h2 k).1, fun h => by
      simp only [joinFact, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (h1 k).2 h
      · exact (h2 k).2 h⟩

theorem update_le {E : AEnv} {k : Key} {x : Fact} (h : FactLe x (lookup E k)) :
    EnvLe (update E k x) E := by
  cases E with
  | none => trivial
  | some F =>
    simp only [update]
    split_ifs
    · trivial
    · intro k'
      by_cases hk : k' = k
      · subst hk; simpa [Function.update_self, lookup] using h
      · rw [Function.update_of_ne hk]; exact factLe_refl _

theorem refineLeaf_le (E : AEnv) (e : IExpr) (b : Ival) : EnvLe (refineLeaf E e b) E := by
  cases e with
  | feat f =>
    simp only [refineLeaf]
    split_ifs
    · exact envLe_refl _
    · exact update_le ⟨meet_subset_left _ _, id⟩
  | _ => exact envLe_refl _

theorem present_le : ∀ (fs : List String) (E : AEnv), EnvLe (present E fs) E
  | [], E => envLe_refl E
  | f :: fs, E => by
    simp only [present, List.foldl_cons]
    refine envLe_trans (present_le fs _) ?_
    split_ifs
    · exact update_le ⟨subset_refl _, fun _ => by assumption⟩
    · exact envLe_refl _

/-- `assume` only refines. -/
theorem assume_le : ∀ (e : BExpr) (E : AEnv) (t : Bool), EnvLe (assume E e t) E
  | .lit b, E, t => by
    simp only [assume]
    split_ifs
    · trivial
    · exact envLe_refl _
    · trivial
  | .not x, E, t => by
    simp only [assume]
    split_ifs
    · trivial
    · exact assume_le x E _
  | .and x y, E, t => by
    simp only [assume]
    split_ifs
    · trivial
    · exact envLe_trans (assume_le y _ _) (assume_le x E _)
    · exact joinEnv_le (assume_le x E _) (envLe_trans (assume_le y _ _) (assume_le x E _))
  | .or x y, E, t => by
    simp only [assume]
    split_ifs
    · trivial
    · exact joinEnv_le (assume_le x E _) (envLe_trans (assume_le y _ _) (assume_le x E _))
    · exact envLe_trans (assume_le y _ _) (assume_le x E _)
  | .feat f, E, t => by
    simp only [assume]
    split_ifs <;> first | trivial | exact update_le ⟨meet_subset_left _ _, fun h => by cases h⟩
  | .cmp op l r, E, t => by
    simp only [assume]
    split_ifs
    · trivial
    · trivial
    all_goals
      have hp := present_le (depsI l ++ depsI r) E
      split
      · exact hp
      · exact envLe_trans (refineLeaf_le _ _ _) (envLe_trans (refineLeaf_le _ _ _) hp)
  | .ratCmp op l r, E, t => by
    simp only [assume]
    split_ifs
    · trivial
    · trivial
    · exact present_le _ E

/-- The policy walk only refines both environments. -/
theorem walk_le (maxC : Option ℕ) : ∀ {a b : Ty} (p : Pol a b) (E C : AEnv),
    EnvLe (walk maxC p E C).env E ∧ EnvLe (walk maxC p E C).cenv C
  | _, _, .seq p q, E, C => by
    obtain ⟨h1, h2⟩ := walk_le maxC p E C
    obtain ⟨h3, h4⟩ := walk_le maxC q (walk maxC p E C).env (walk maxC p E C).cenv
    exact ⟨envLe_trans h3 h1, envLe_trans h4 h2⟩
  | _, _, .filter e, E, C => ⟨assume_le e E true, envLe_refl C⟩
  | _, _, .ite c p q, E, C => by
    obtain ⟨h1, h2⟩ := walk_le maxC p (assume E c true) (assume C c true)
    obtain ⟨h3, h4⟩ := walk_le maxC q (assume E c false) (assume C c false)
    exact ⟨joinEnv_le (envLe_trans h1 (assume_le c E _)) (envLe_trans h3 (assume_le c E _)),
      joinEnv_le (envLe_trans h2 (assume_le c C _)) (envLe_trans h4 (assume_le c C _))⟩
  | _, _, .both p q, E, C => by
    obtain ⟨h1, h2⟩ := walk_le maxC p E C
    obtain ⟨h3, h4⟩ := walk_le maxC q E C
    exact ⟨joinEnv_le h1 h3, joinEnv_le h2 h4⟩
  | _, _, .id, E, C | _, _, .rank _, E, C | _, _, .take _, E, C | _, _, .best _, E, C
  | _, _, .greedy _ _, E, C | _, _, .pack _, E, C | _, _, .fst, E, C | _, _, .snd, E, C
  | _, _, .guard _, E, C | _, _, .accept, E, C | _, _, .reject _, E, C
  | _, _, .compute _, E, C | _, _, .aggregate _ _, E, C | _, _, .require _ _ _ _, E, C =>
    ⟨envLe_refl E, envLe_refl C⟩

/-! ## Witnesses -/

/-- A witness: values (`none` is missing) for some integer and Boolean
features (`Analysis.witness`). -/
structure Wit where
  ints : List (String × Option ℤ)
  bools : List (String × Option Bool)

/-- The witness, completed by `ρ₀` for the features it does not mention
(draws come from `ρ₀`). -/
def ov (ρ₀ : Valuation) (w : Wit) : Valuation where
  int f := match w.ints.lookup f with
    | some v => v
    | none => ρ₀.int f
  bool f := match w.bools.lookup f with
    | some v => v
    | none => ρ₀.bool f
  draw := ρ₀.draw

/-- Every value of the witness lies in its feature's fact in `E`
(`candidates` draws from `lookup env id`). -/
def WitIn (E : AEnv) (w : Wit) : Prop :=
  (∀ f v, w.ints.lookup f = some v → FactOKI (lookup E (f, .int)) v) ∧
    (∀ f v, w.bools.lookup f = some v → FactOKB (lookup E (f, .bool)) v)

theorem factOKI_mono {x y : Fact} (h : FactLe x y) : ∀ {v : Option ℤ}, FactOKI x v → FactOKI y v
  | none, hv => h.2 hv
  | some _, hv => ⟨hv.1, mem_of_subset h.1 hv.2⟩

theorem factOKB_mono {x y : Fact} (h : FactLe x y) : ∀ {v : Option Bool}, FactOKB x v → FactOKB y v
  | none, hv => h.2 hv
  | some _, hv => mem_of_subset h.1 hv

/-- A witness in an environment below the contracts, completed by an
admissible valuation, is admissible. -/
theorem ov_admissible {contracts : Key → Option Contract} {E : AEnv} {w : Wit} {ρ₀ : Valuation}
    (hle : EnvLe E (topEnv contracts)) (hw : WitIn E w) (h0 : Admissible contracts ρ₀) :
    Admissible contracts (ov ρ₀ w) := by
  cases E with
  | none =>
    -- An unreachable site has no witness worth checking; every lookup is
    -- `⟨bot, false⟩`, so a witness value is impossible, and the empty
    -- witness gives `ρ₀`.
    intro k
    obtain ⟨f, ty⟩ := k
    cases ty with
    | int =>
      show FactOKI _ ((ov ρ₀ w).int f)
      simp only [ov]
      cases hl : w.ints.lookup f with
      | none => exact h0 (f, .int)
      | some v =>
        have := hw.1 f v hl
        cases v with
        | none => simp [lookup, FactOKI] at this
        | some z => exact absurd this.2 (by simp [lookup, mem])
    | bool =>
      show FactOKB _ ((ov ρ₀ w).bool f)
      simp only [ov]
      cases hl : w.bools.lookup f with
      | none => exact h0 (f, .bool)
      | some v =>
        have := hw.2 f v hl
        cases v with
        | none => simp [lookup, FactOKB] at this
        | some z => exact absurd this (by simp only [lookup, FactOKB, mem]; exact id)
  | some F =>
    intro k
    obtain ⟨f, ty⟩ := k
    have hk := hle (f, ty)
    cases ty with
    | int =>
      show FactOKI _ ((ov ρ₀ w).int f)
      simp only [ov]
      cases hl : w.ints.lookup f with
      | none => exact h0 (f, .int)
      | some v => exact factOKI_mono hk (hw.1 f v hl)
    | bool =>
      show FactOKB _ ((ov ρ₀ w).bool f)
      simp only [ov]
      cases hl : w.bools.lookup f with
      | none => exact h0 (f, .bool)
      | some v => exact factOKB_mono hk (hw.2 f v hl)

/-- **V2 (witness correctness).** Let a site be analysed under an
environment `E` below `top_env(contracts)` (by `walk_le` and `assume_le`,
every environment of the analysis is), and let a witness with values in
`E`'s facts pass `search`'s re-evaluation: every path condition takes its
recorded value and the site's result satisfies the failure predicate
`fails` (an evaluation error of the reported kind, or a value the site's
post-check rejects). Then there is an admissible valuation, satisfying the
draw contract if `ρ₀` does, under which the same holds. -/
theorem v2 {contracts : Key → Option Contract} {E : AEnv} {w : Wit} {ρ₀ : Valuation}
    (hle : EnvLe E (topEnv contracts)) (hw : WitIn E w) (h0 : Admissible contracts ρ₀)
    (conds : List (BExpr × Bool)) (e : IExpr) (fails : Except Err ℤ → Prop)
    (hc : ∀ c ∈ conds, evalB (ov ρ₀ w) c.1 = .ok c.2) (hf : fails (evalI (ov ρ₀ w) e)) :
    ∃ ρ, Admissible contracts ρ ∧ (ρ₀.DrawOK → ρ.DrawOK) ∧
      (∀ c ∈ conds, evalB ρ c.1 = .ok c.2) ∧ fails (evalI ρ e) :=
  ⟨ov ρ₀ w, ov_admissible hle hw h0, id, hc, hf⟩

/-- V2 for Boolean sites (guards, filters, conditions). -/
theorem v2B {contracts : Key → Option Contract} {E : AEnv} {w : Wit} {ρ₀ : Valuation}
    (hle : EnvLe E (topEnv contracts)) (hw : WitIn E w) (h0 : Admissible contracts ρ₀)
    (conds : List (BExpr × Bool)) (e : BExpr) (fails : Except Err Bool → Prop)
    (hc : ∀ c ∈ conds, evalB (ov ρ₀ w) c.1 = .ok c.2) (hf : fails (evalB (ov ρ₀ w) e)) :
    ∃ ρ, Admissible contracts ρ ∧ (ρ₀.DrawOK → ρ.DrawOK) ∧
      (∀ c ∈ conds, evalB ρ c.1 = .ok c.2) ∧ fails (evalB ρ e) :=
  ⟨ov ρ₀ w, ov_admissible hle hw h0, id, hc, hf⟩

/-- V2 for rational sites (ranking keys). -/
theorem v2Q {contracts : Key → Option Contract} {E : AEnv} {w : Wit} {ρ₀ : Valuation}
    (hle : EnvLe E (topEnv contracts)) (hw : WitIn E w) (h0 : Admissible contracts ρ₀)
    (conds : List (BExpr × Bool)) (e : QExpr) (fails : Except Err ℚ → Prop)
    (hc : ∀ c ∈ conds, evalB (ov ρ₀ w) c.1 = .ok c.2) (hf : fails (evalQ (ov ρ₀ w) e)) :
    ∃ ρ, Admissible contracts ρ ∧ (ρ₀.DrawOK → ρ.DrawOK) ∧
      (∀ c ∈ conds, evalB ρ c.1 = .ok c.2) ∧ fails (evalQ ρ e) :=
  ⟨ov ρ₀ w, ov_admissible hle hw h0, id, hc, hf⟩

/-- Every environment of a policy walk started at `top_env` is below it. -/
theorem walk_top (maxC : Option ℕ) (contracts : Key → Option Contract) {a b : Ty} (p : Pol a b) :
    EnvLe (walk maxC p (topEnv contracts) (topEnv contracts)).env (topEnv contracts) ∧
      EnvLe (walk maxC p (topEnv contracts) (topEnv contracts)).cenv (topEnv contracts) :=
  walk_le maxC p _ _

/-- A path-conditioned site environment, `assume` of an environment below
the contracts, is below them too. -/
theorem assume_top {contracts : Key → Option Contract} {E : AEnv}
    (h : EnvLe E (topEnv contracts)) (e : BExpr) (t : Bool) :
    EnvLe (assume E e t) (topEnv contracts) :=
  envLe_trans (assume_le e E t) h

end PolicyAlgebra
