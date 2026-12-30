import PolicyAlgebra.PolicyLaws
import PolicyAlgebra.Soundness

/-!
# M4 · Policy-level analysis soundness (S3) and V1 for policies

Model of `Analysis.walk` (`lib/analysis.ml`, *Policies*). Specification:
`docs/analysis.md` §5 (S3) and §6 (V1).

**Two environments.** The walk keeps two abstract environments:
* `env`, what holds of every candidate that reaches a stage. Filters refine
  it: a candidate past `filter p` satisfied `p`.
* `cenv`, what holds of the snapshot. Context expressions (budgets, pack
  limits, `compute`, `if_` conditions, `min_of`/`max_of` defaults, `require`
  thresholds) are analysed under it. Filters do not refine it: a context
  expression is evaluated whether or not any candidate passed the filter.

Formalizing S3 found that the analysis used one environment for both
(`walk1` below), which is unsound: `c18` and `c18'` are policies the old
analysis proved safe that fail (C18). The OCaml analysis was corrected to keep the two
environments (ADR 0025); `walk` models the corrected analysis.

**Hypotheses of S3.** Every valuation lies in its environment (initially:
satisfies the contracts, A4); draws meet their contract (`DrawOK`); every
`if_` condition has the same value under a candidate's valuation as under the
snapshot's (`Consistent`: a context expression reads only the snapshot, which
OCaml's `scope` type guarantees); and, for sums, collections have at most
`max_candidates` members.
-/

set_option linter.unusedSectionVars false

namespace PolicyAlgebra

open Ival

/-! ## The walk -/

/-- What a walk computes: the environment of the candidates after the stage,
that of the snapshot, and every check, in the order OCaml records nodes. -/
structure WOut where
  env : AEnv
  cenv : AEnv
  checks : List Check

/-- `nonneg_site`: an amount's own checks, then whether it can be negative. -/
def nonnegChecks (E : AEnv) (e : IExpr) (k : Kind) : List Check :=
  (absI E e).checks ++ mask E [⟨k, nonnegCheck (absI E e).v⟩]

/-- The implicit overflow check of `sum` (`Analysis.aggregate`). -/
def sumStatus (maxC : Option ℕ) (x : Ival) : Status :=
  if x = point 0 ∨ x = bot then .impossible
  else
    match maxC with
    | none => .possible
    | some n => overflowCheck (mul x (I 0 n))

/-- `Analysis.aggregate`. The default of `min_of`/`max_of` is a context
expression: it is analysed under the snapshot's environment. -/
def aggChecks (maxC : Option ℕ) (E C : AEnv) : Agg → List Check
  | .count => []
  | .sum e => (absI E e).checks ++ mask E [⟨.overflow, sumStatus maxC (absI E e).v⟩]
  | .minOr e d => (absI E e).checks ++ (absI C d).checks
  | .maxOr e d => (absI E e).checks ++ (absI C d).checks

def keyChecks (E : AEnv) (ks : List RKey) : List Check := ks.flatMap fun k => (absQ E k.e).checks

def packChecks (E C : AEnv) (rs : List Res) : List Check :=
  rs.flatMap fun r => nonnegChecks C r.limit .negBudget ++ nonnegChecks E r.demand .negCost

/-- `Analysis.walk`, with the context environment kept apart. -/
def walk (maxC : Option ℕ) : {a b : Ty} → Pol a b → AEnv → AEnv → WOut
  | _, _, .id, E, C => ⟨E, C, []⟩
  | _, _, .seq p q, E, C =>
    let w₁ := walk maxC p E C
    let w₂ := walk maxC q w₁.env w₁.cenv
    ⟨w₂.env, w₂.cenv, w₁.checks ++ w₂.checks⟩
  | _, _, .filter e, E, C => ⟨assume E e true, C, (absB E e).checks⟩
  | _, _, .rank ks, E, C => ⟨E, C, keyChecks E ks⟩
  | _, _, .take _, E, C => ⟨E, C, []⟩
  | _, _, .best ks, E, C => ⟨E, C, keyChecks E ks⟩
  | _, _, .greedy cost budget, E, C =>
    ⟨E, C, nonnegChecks C budget .negBudget ++ nonnegChecks E cost .negCost⟩
  | _, _, .pack rs, E, C => ⟨E, C, packChecks E C rs⟩
  | _, _, .ite c p q, E, C =>
    let w₁ := walk maxC p (assume E c true) (assume C c true)
    let w₂ := walk maxC q (assume E c false) (assume C c false)
    ⟨joinEnv w₁.env w₂.env, joinEnv w₁.cenv w₂.cenv, (absB C c).checks ++ w₁.checks ++ w₂.checks⟩
  | _, _, .both p q, E, C =>
    let w₁ := walk maxC p E C
    let w₂ := walk maxC q E C
    ⟨joinEnv w₁.env w₂.env, joinEnv w₁.cenv w₂.cenv, w₁.checks ++ w₂.checks⟩
  | _, _, .fst, E, C => ⟨E, C, []⟩
  | _, _, .snd, E, C => ⟨E, C, []⟩
  | _, _, .guard p, E, C => ⟨E, C, (absB E p).checks⟩
  | _, _, .accept, E, C => ⟨E, C, []⟩
  | _, _, .reject _, E, C => ⟨E, C, []⟩
  | _, _, .compute e, E, C => ⟨E, C, (absI C e).checks⟩
  | _, _, .aggregate _ g, E, C => ⟨E, C, aggChecks maxC E C g⟩
  | _, _, .require _ g _ k, E, C => ⟨E, C, aggChecks maxC E C g ++ (absI C k).checks⟩

/-- The `if_` conditions of a policy. -/
def Pol.conds : {a b : Ty} → Pol a b → List BExpr
  | _, _, .seq p q => p.conds ++ q.conds
  | _, _, .ite c p q => c :: (p.conds ++ q.conds)
  | _, _, .both p q => p.conds ++ q.conds
  | _, _, _ => []

/-- A collection has at most `n` members, componentwise. -/
def Bounded (n : ℕ) : {t : Ty} → t.denote → Prop
  | .set, x => x.length ≤ n
  | .ranked, x => x.length ≤ n
  | .sel, x => x.length ≤ n
  | .alloc, x => x.selected.length ≤ n
  | .packing, x => x.selected.length ≤ n
  | .int, _ => True
  | .verdict _, .accepted y => Bounded n y
  | .verdict _, .rejected _ _ => True
  | .pair _ _, (y, z) => Bounded n y ∧ Bounded n z

/-! ## Outputs are made of input candidates -/

theorem members_sub {a : Ty} (m : Members a) (x : a.denote) : ∀ c ∈ m.get x, c ∈ cands x := by
  cases m <;> intro c hc <;> exact hc

theorem members_bounded {a : Ty} (m : Members a) (x : a.denote) {n : ℕ} (h : Bounded n x) :
    (m.get x).length ≤ n := by
  cases m <;> exact h

theorem bestScan_mem :
    ∀ (c : Option (List ℚ × Cand)) (l : List (List ℚ × Cand)) {m},
      bestScan c l = some m → c = some m ∨ m ∈ l
  | c, [], m, h => Or.inl h
  | none, p :: ps, m, h => by
    rcases bestScan_mem (some p) ps h with e | e
    · cases e; exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ e)
  | some c, p :: ps, m, h => by
    simp only [bestScan] at h
    split_ifs at h
    · rcases bestScan_mem _ ps h with e | e
      · exact Or.inl e
      · exact Or.inr (List.mem_cons_of_mem _ e)
    · rcases bestScan_mem _ ps h with e | e
      · cases e; exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ e)

theorem bestC_sublen {ks : List RKey} {xs ys : List Cand} (h : bestC ks xs = .ok ys) :
    (∀ c ∈ ys, c ∈ xs) ∧ ys.length ≤ xs.length := by
  unfold bestC at h
  cases hk : keyed ks xs with
  | error e => rw [hk] at h; cases h
  | ok l =>
    rw [hk] at h; cases h
    have hl := (keyed_ok ks hk).1
    cases hb : bestScan none l with
    | none => simp
    | some m =>
      rcases bestScan_mem none l hb with e | e
      · cases e
      · have : m.2 ∈ xs := by rw [← hl]; exact List.mem_map_of_mem e
        refine ⟨by simpa using this, ?_⟩
        simp only [Option.map_some, Option.toList_some, List.length_singleton]
        exact List.length_pos_of_mem this

theorem greedyC_sub {σ : Valuation} {c b : IExpr} {xs : List Cand} {a : Alloc}
    (h : greedyC σ c b xs = .ok a) : a.selected.Sublist xs := by
  have := greedy_feasible σ c b xs a (by simpa [run] using h)
  exact this.2.2.2.2.1

theorem packC_sub {σ : Valuation} {rs : List Res} {xs : List Cand} {P : Packing}
    (h : packC σ rs xs = .ok P) : P.selected.Sublist xs :=
  (mr1 σ rs xs P (by simpa [run] using h)).2

/-- Every candidate of a policy's output is a candidate of its input, and an
output collection is no larger than the input's. -/
theorem run_sub (σ : Valuation) :
    ∀ {a b : Ty} (p : Pol a b) (x : a.denote) {y : b.denote}, run σ p x = .ok y →
      (∀ c ∈ cands y, c ∈ cands x) ∧ ∀ n, Bounded n x → Bounded n y
  | _, _, .id, x, y, h => by cases h; exact ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .seq p q, x, y, h => by
    simp only [run] at h
    cases hp : run σ p x with
    | error e => rw [hp] at h; cases h
    | ok z =>
      rw [hp] at h
      obtain ⟨a1, a2⟩ := run_sub σ p x hp
      obtain ⟨b1, b2⟩ := run_sub σ q z h
      exact ⟨fun c hc => a1 c (b1 c hc), fun n hn => b2 n (a2 n hn)⟩
  | _, _, .filter e, x, y, h => by
    simp only [run, liftP] at h
    cases hf : filterC e x with
    | error er => rw [hf] at h; cases h
    | ok ys =>
      rw [hf] at h; cases h
      have := filterC_sublist e hf
      exact ⟨fun c hc => this.subset hc, fun n hn => le_trans this.length_le hn⟩
  | _, _, .rank ks, x, y, h => by
    simp only [run, liftP] at h
    cases hr : rankC ks x with
    | error er => rw [hr] at h; cases h
    | ok ys =>
      rw [hr] at h; cases h
      have := rankC_perm hr
      exact ⟨fun c hc => this.subset hc, fun n hn => by
        simp only [Bounded] at hn ⊢; rw [this.length_eq]; exact hn⟩
  | _, _, .take k, x, y, h => by
    simp only [run, takeC] at h
    split_ifs at h
    cases h
    exact ⟨fun c hc => List.mem_of_mem_take hc, fun n hn =>
      le_trans (List.take_sublist _ _).length_le hn⟩
  | _, _, .best ks, x, y, h => by
    simp only [run, liftP] at h
    cases hb : bestC ks x with
    | error er => rw [hb] at h; cases h
    | ok ys =>
      rw [hb] at h; cases h
      obtain ⟨b1, b2⟩ := bestC_sublen hb
      exact ⟨b1, fun n hn => le_trans b2 hn⟩
  | _, _, .greedy c b, x, y, h => by
    simp only [run] at h
    have := greedyC_sub h
    exact ⟨fun c hc => this.subset hc, fun n hn => le_trans this.length_le hn⟩
  | _, _, .pack rs, x, y, h => by
    simp only [run] at h
    have := packC_sub h
    exact ⟨fun c hc => this.subset hc, fun n hn => le_trans this.length_le hn⟩
  | _, _, .ite c p q, x, y, h => by
    simp only [run] at h
    cases hc : evalB σ c with
    | error e => rw [hc] at h; cases h
    | ok v =>
      rw [hc] at h
      cases v
      · exact run_sub σ q x h
      · exact run_sub σ p x h
  | _, _, .both p q, x, y, h => by
    simp only [run] at h
    cases hp : run σ p x with
    | error e => rw [hp] at h; cases h
    | ok y₁ =>
      rw [hp] at h; simp only at h
      cases hq : run σ q x with
      | error e => rw [hq] at h; cases h
      | ok y₂ =>
        rw [hq] at h; cases h
        obtain ⟨a1, a2⟩ := run_sub σ p x hp
        obtain ⟨b1, b2⟩ := run_sub σ q x hq
        refine ⟨fun c hc => ?_, fun n hn => ⟨a2 n hn, b2 n hn⟩⟩
        rcases List.mem_append.1 hc with hc | hc
        · exact a1 c hc
        · exact b1 c hc
  | _, _, .fst, (x₁, x₂), y, h => by
    cases h; exact ⟨fun c hc => List.mem_append_left _ hc, fun n hn => hn.1⟩
  | _, _, .snd, (x₁, x₂), y, h => by
    cases h; exact ⟨fun c hc => List.mem_append_right _ hc, fun n hn => hn.2⟩
  | _, _, .guard p, x, y, h => by
    simp only [run] at h
    cases hv : violations p x with
    | error e => rw [hv] at h; cases h
    | ok vs =>
      rw [hv] at h
      cases vs with
      | nil => cases h; exact ⟨fun c hc => hc, fun n hn => hn⟩
      | cons w ws => cases h; exact ⟨fun c hc => by simp [cands] at hc, fun _ _ => trivial⟩
  | _, _, .accept, x, y, h => by cases h; exact ⟨fun c hc => hc, fun n hn => hn⟩
  | _, _, .reject _, x, y, h => by cases h; exact ⟨fun c hc => by simp [cands] at hc, fun _ _ => trivial⟩
  | _, _, .compute _, x, y, h => ⟨fun c hc => by simp [cands] at hc, fun _ _ => trivial⟩
  | _, _, .aggregate _ _, x, y, h => ⟨fun c hc => by simp [cands] at hc, fun _ _ => trivial⟩
  | _, _, .require m g op k, x, y, h => by
    simp only [run] at h
    cases ha : aggC σ g (m.get x) with
    | error e => rw [ha] at h; cases h
    | ok v =>
      rw [ha] at h; simp only at h
      cases hk : evalI σ k with
      | error e => rw [hk] at h; cases h
      | ok bnd =>
        rw [hk] at h; simp only at h
        split_ifs at h
        · cases h; exact ⟨fun c hc => hc, fun n hn => hn⟩
        · cases h; exact ⟨fun c hc => by simp [cands] at hc, fun _ _ => trivial⟩

/-! ## Flagged failures -/

/-- A policy error is flagged: its kind has a check that is not `Impossible`.
Invalid parameters are not analysed (validation rules them out). -/
def FlaggedP : PErr → List Check → Prop
  | .expr e, cs => Flagged e.kind cs
  | .negBudget _, cs => Flagged .negBudget cs
  | .negCost _ _, cs => Flagged .negCost cs
  | .invalid _, _ => False

theorem flagged_mono {k : Kind} {a b : List Check} (h : Flagged k a) (hs : ∀ c ∈ a, c ∈ b) :
    Flagged k b := by
  obtain ⟨c, hc, h1, h2⟩ := h; exact ⟨c, hs c hc, h1, h2⟩

theorem flaggedP_mono {e : PErr} {a b : List Check} (h : FlaggedP e a) (hs : ∀ c ∈ a, c ∈ b) :
    FlaggedP e b := by
  cases e <;> simp only [FlaggedP] at h ⊢ <;> exact flagged_mono h hs

/-- S3's conclusion for one stage: a success's candidates lie in the output
environment and the snapshot in the output context environment; a failure
is flagged. -/
def ResP (σ : Valuation) {b : Ty} (r : Except PErr b.denote) (w : WOut) : Prop :=
  match r with
  | .ok y => (∀ c ∈ cands y, InEnv c.ρ w.env) ∧ InEnv σ w.cenv
  | .error e => FlaggedP e w.checks

/-! ## Expression sites -/

section Sites

variable {ρ : Valuation} (hd : ρ.DrawOK)

include hd

theorem flagI {e : IExpr} {E : AEnv} (hwf : WFI e) (hE : InEnv ρ E) {er : Err}
    (h : evalI ρ e = .error er) : Flagged er.kind (absI E e).checks := by
  have := soundI hd e E hwf hE; rw [h] at this; exact this

theorem valI {e : IExpr} {E : AEnv} (hwf : WFI e) (hE : InEnv ρ E) {v : ℤ}
    (h : evalI ρ e = .ok v) : Fits v ∧ mem v (absI E e).v := by
  have := soundI hd e E hwf hE; rw [h] at this; exact this

theorem flagB {e : BExpr} {E : AEnv} (hwf : WFB e) (hE : InEnv ρ E) {er : Err}
    (h : evalB ρ e = .error er) : Flagged er.kind (absB E e).checks := by
  have := soundB hd e E hwf hE; rw [h] at this; exact this

theorem flagQ {e : QExpr} {E : AEnv} (hwf : WFQ e) (hE : InEnv ρ E) {er : Err}
    (h : evalQ ρ e = .error er) : Flagged er.kind (absQ E e).checks := by
  have := soundQ hd e E hwf hE; rw [h] at this; exact this

/-- A failing amount is flagged among its site's checks. -/
theorem nonneg_err {e : IExpr} {E : AEnv} {k : Kind} (hwf : WFI e) (hE : InEnv ρ E) {er : Err}
    (h : evalI ρ e = .error er) : Flagged er.kind (nonnegChecks E e k) :=
  flagged_mono (flagI hd hwf hE h) (fun _ hc => List.mem_append_left _ hc)

/-- A negative amount is flagged by its site's non-negativity check. -/
theorem nonneg_neg {e : IExpr} {E : AEnv} {k : Kind} (hwf : WFI e) (hE : InEnv ρ E) {v : ℤ}
    (h : evalI ρ e = .ok v) (hv : v < 0) : Flagged k (nonnegChecks E e k) := by
  obtain ⟨F, rfl⟩ := inEnv_some hE
  have hm := (valI hd hwf hE h).2
  refine ⟨⟨k, nonnegCheck (absI (some F) e).v⟩, List.mem_append_right _ ?_, rfl,
    nonnegCheck_ne hm hv⟩
  simp [mask]

end Sites

/-! ## The primitives -/

theorem filterC_err (p : BExpr) :
    ∀ {xs : List Cand} {er : Err}, filterC p xs = .error er → ∃ y ∈ xs, evalB y.ρ p = .error er
  | [], er, h => by simp [filterC] at h
  | x :: xs, er, h => by
    simp only [filterC] at h
    cases hx : evalB x.ρ p with
    | error e => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self .., hx⟩
    | ok b =>
      rw [hx] at h
      cases hr : filterC p xs with
      | error e =>
        rw [hr] at h; cases h
        obtain ⟨y, hy, he⟩ := filterC_err p hr
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
      | ok zs => rw [hr] at h; cases h

theorem evalKeys_err (x : Cand) :
    ∀ {ks : List RKey} {er : Err}, evalKeys x ks = .error er → ∃ k ∈ ks, evalQ x.ρ k.e = .error er
  | [], er, h => by simp [evalKeys] at h
  | k :: ks, er, h => by
    simp only [evalKeys] at h
    cases hk : evalQ x.ρ k.e with
    | error e => rw [hk] at h; cases h; exact ⟨k, List.mem_cons_self .., hk⟩
    | ok v =>
      rw [hk] at h
      cases hr : evalKeys x ks with
      | error e =>
        rw [hr] at h; cases h
        obtain ⟨k', hk', he⟩ := evalKeys_err x hr
        exact ⟨k', List.mem_cons_of_mem _ hk', he⟩
      | ok vs => rw [hr] at h; cases h

theorem keyed_err (ks : List RKey) :
    ∀ {xs : List Cand} {er : Err}, keyed ks xs = .error er →
      ∃ y ∈ xs, ∃ k ∈ ks, evalQ y.ρ k.e = .error er
  | [], er, h => by simp [keyed] at h
  | x :: xs, er, h => by
    simp only [keyed] at h
    cases hx : evalKeys x ks with
    | error e =>
      rw [hx] at h; cases h
      obtain ⟨k, hk, he⟩ := evalKeys_err x hx
      exact ⟨x, List.mem_cons_self .., k, hk, he⟩
    | ok v =>
      rw [hx] at h
      cases hr : keyed ks xs with
      | error e =>
        rw [hr] at h; cases h
        obtain ⟨y, hy, k, hk, he⟩ := keyed_err ks hr
        exact ⟨y, List.mem_cons_of_mem _ hy, k, hk, he⟩
      | ok r => rw [hr] at h; cases h

theorem violations_err (p : BExpr) :
    ∀ {xs : List Cand} {er : Err}, violations p xs = .error er → ∃ y ∈ xs, evalB y.ρ p = .error er
  | [], er, h => by simp [violations] at h
  | x :: xs, er, h => by
    simp only [violations] at h
    cases hx : evalB x.ρ p with
    | error e => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self .., hx⟩
    | ok b =>
      rw [hx] at h
      cases hr : violations p xs with
      | error e =>
        rw [hr] at h; cases h
        obtain ⟨y, hy, he⟩ := violations_err p hr
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
      | ok zs => rw [hr] at h; cases h

theorem evalCosts_err (x : Cand) :
    ∀ {rs : List Res} {er : Err}, evalCosts x rs = .error er → ∃ r ∈ rs, evalI x.ρ r.demand = .error er
  | [], er, h => by simp [evalCosts] at h
  | r :: rs, er, h => by
    simp only [evalCosts] at h
    cases hc : evalI x.ρ r.demand with
    | error e => rw [hc] at h; cases h; exact ⟨r, List.mem_cons_self .., hc⟩
    | ok c =>
      rw [hc] at h
      cases hr : evalCosts x rs with
      | error e =>
        rw [hr] at h; cases h
        obtain ⟨r', hr', he⟩ := evalCosts_err x hr
        exact ⟨r', List.mem_cons_of_mem _ hr', he⟩
      | ok cs => rw [hr] at h; cases h

theorem evalCosts_mem (x : Cand) :
    ∀ {rs : List Res} {cs : List ℤ}, evalCosts x rs = .ok cs →
      ∀ c ∈ cs, ∃ r ∈ rs, evalI x.ρ r.demand = .ok c
  | [], cs, h => by simp [evalCosts] at h; subst h; simp
  | r :: rs, cs, h => by
    simp only [evalCosts] at h
    cases hc : evalI x.ρ r.demand with
    | error e => rw [hc] at h; cases h
    | ok c =>
      rw [hc] at h
      cases hr : evalCosts x rs with
      | error e => rw [hr] at h; cases h
      | ok cs' =>
        rw [hr] at h; cases h
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨r, List.mem_cons_self .., hc⟩
        · obtain ⟨r', hr', he⟩ := evalCosts_mem x hr d hd
          exact ⟨r', List.mem_cons_of_mem _ hr', he⟩

theorem evalLimits_err (σ : Valuation) :
    ∀ {rs : List Res} {er : Err}, evalLimits σ rs = .error er → ∃ r ∈ rs, evalI σ r.limit = .error er
  | [], er, h => by simp [evalLimits] at h
  | r :: rs, er, h => by
    simp only [evalLimits] at h
    cases hc : evalI σ r.limit with
    | error e => rw [hc] at h; cases h; exact ⟨r, List.mem_cons_self .., hc⟩
    | ok c =>
      rw [hc] at h
      cases hr : evalLimits σ rs with
      | error e =>
        rw [hr] at h; cases h
        obtain ⟨r', hr', he⟩ := evalLimits_err σ hr
        exact ⟨r', List.mem_cons_of_mem _ hr', he⟩
      | ok cs => rw [hr] at h; cases h

theorem evalLimits_mem (σ : Valuation) :
    ∀ {rs : List Res} {bs : List ℤ}, evalLimits σ rs = .ok bs →
      ∀ b ∈ bs, ∃ r ∈ rs, evalI σ r.limit = .ok b
  | [], bs, h => by simp [evalLimits] at h; subst h; simp
  | r :: rs, bs, h => by
    simp only [evalLimits] at h
    cases hc : evalI σ r.limit with
    | error e => rw [hc] at h; cases h
    | ok c =>
      rw [hc] at h
      cases hr : evalLimits σ rs with
      | error e => rw [hr] at h; cases h
      | ok cs' =>
        rw [hr] at h; cases h
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨r, List.mem_cons_self .., hc⟩
        · obtain ⟨r', hr', he⟩ := evalLimits_mem σ hr d hd
          exact ⟨r', List.mem_cons_of_mem _ hr', he⟩

theorem find?_neg {l : List ℤ} {c : ℤ} (h : l.find? (· < 0) = some c) : c ∈ l ∧ c < 0 :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Every candidate the stage reads is in the candidate environment and
meets the draw contract. -/
def AllIn (E : AEnv) (xs : List Cand) : Prop := ∀ y ∈ xs, InEnv y.ρ E ∧ y.ρ.DrawOK

theorem greedyScan_s3 (cost : IExpr) (E : AEnv) (hwf : WFI cost) :
    ∀ {rem : ℤ} {xs : List Cand} {e : PErr}, greedyScan cost rem xs = .error e → AllIn E xs →
      FlaggedP e (nonnegChecks E cost .negCost)
  | rem, [], e, h, _ => by simp [greedyScan] at h
  | rem, x :: xs, e, h, hx => by
    have hx0 := hx x (List.mem_cons_self ..)
    have hxs : AllIn E xs := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    simp only [greedyScan] at h
    cases hc : evalI x.ρ cost with
    | error e' => rw [hc] at h; cases h; exact nonneg_err hx0.2 hwf hx0.1 hc
    | ok c =>
      rw [hc] at h; simp only at h
      split_ifs at h with h1 h2
      · cases h; exact nonneg_neg hx0.2 hwf hx0.1 hc h1
      · cases hs : greedyScan cost (rem - c) xs with
        | error e' => rw [hs] at h; cases h; exact greedyScan_s3 cost E hwf hs hxs
        | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h
      · cases hs : greedyScan cost rem xs with
        | error e' => rw [hs] at h; cases h; exact greedyScan_s3 cost E hwf hs hxs
        | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h

theorem mem_packChecks {E C : AEnv} {rs : List Res} {r : Res} (hr : r ∈ rs) :
    (∀ c ∈ nonnegChecks C r.limit .negBudget, c ∈ packChecks E C rs) ∧
      ∀ c ∈ nonnegChecks E r.demand .negCost, c ∈ packChecks E C rs := by
  constructor <;> intro c hc <;> simp only [packChecks, List.mem_flatMap] <;>
    exact ⟨r, hr, by simp [hc]⟩

theorem packScan_s3 (names : List String) (rs : List Res) (E C : AEnv)
    (hwf : ∀ r ∈ rs, WFI r.demand ∧ WFI r.limit) :
    ∀ {rem : List ℤ} {xs : List Cand} {e : PErr}, packScan names rs rem xs = .error e →
      AllIn E xs → FlaggedP e (packChecks E C rs)
  | rem, [], e, h, _ => by simp [packScan] at h
  | rem, x :: xs, e, h, hx => by
    have hx0 := hx x (List.mem_cons_self ..)
    have hxs : AllIn E xs := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    simp only [packScan] at h
    cases hc : evalCosts x rs with
    | error e' =>
      rw [hc] at h; cases h
      obtain ⟨r, hr, he⟩ := evalCosts_err x hc
      exact flagged_mono (nonneg_err hx0.2 (hwf r hr).1 hx0.1 he) (mem_packChecks hr).2
    | ok cs =>
      rw [hc] at h; simp only at h
      cases hf : cs.find? (· < 0) with
      | some c =>
        rw [hf] at h; cases h
        obtain ⟨hcm, hneg⟩ := find?_neg hf
        obtain ⟨r, hr, he⟩ := evalCosts_mem x hc c hcm
        exact flagged_mono (nonneg_neg hx0.2 (hwf r hr).1 hx0.1 he hneg) (mem_packChecks hr).2
      | none =>
        rw [hf] at h; simp only at h
        split_ifs at h
        · cases hs : packScan names rs (List.zipWith (· - ·) rem cs) xs with
          | error e' => rw [hs] at h; cases h; exact packScan_s3 names rs E C hwf hs hxs
          | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h
        · cases hs : packScan names rs rem xs with
          | error e' => rw [hs] at h; cases h; exact packScan_s3 names rs E C hwf hs hxs
          | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h

/-- The partial sums of `k` values in `X`. -/
def SumIn (X : Ival) (k : ℕ) (acc : ℤ) : Prop :=
  match X with
  | .bot => k = 0 ∧ acc = 0
  | .I lo hi => (k : ℤ) * lo ≤ acc ∧ acc ≤ (k : ℤ) * hi

theorem mem_of_between {T : Ival} {p q s : ℤ} (hp : mem p T) (hq : mem q T) (h1 : p ≤ s)
    (h2 : s ≤ q) : mem s T := by
  cases T with
  | bot => exact hp.elim
  | I a b => exact ⟨le_trans hp.1 h1, le_trans h2 hq.2⟩

/-- The implicit overflow check of a sum flags every overflow of a partial
sum of at most `max_candidates` values in the term's range. -/
theorem sumStatus_ne {X : Ival} {k : ℕ} {acc v : ℤ} {maxC : Option ℕ} (hacc : SumIn X k acc)
    (hv : mem v X) (hnf : ¬ Fits (acc + v)) (hn : ∀ n, maxC = some n → k + 1 ≤ n) :
    sumStatus maxC X ≠ .impossible := by
  cases X with
  | bot => exact hv.elim
  | I lo hi =>
    simp only [SumIn] at hacc
    unfold sumStatus
    by_cases hz : I lo hi = point 0
    · exfalso
      simp only [point, Ival.I.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      have : v = 0 := le_antisymm hv.2 hv.1
      subst this
      have : acc = 0 := by simp at hacc; omega
      subst this
      exact hnf (by simp [Fits, minI, maxI])
    · rw [ite_eq_right (by simp [hz])]
      cases maxC with
      | none => simp
      | some n =>
        simp only
        have hk := hn n rfl
        have hlo : mem lo (I lo hi) := ⟨le_rfl, le_trans hv.1 hv.2⟩
        have hhi : mem hi (I lo hi) := ⟨le_trans hv.1 hv.2, le_rfl⟩
        have hkn : mem ((k : ℤ) + 1) (I 0 n) := ⟨by omega, by exact_mod_cast hk⟩
        have m1 := mem_mul hlo hkn
        have m2 := mem_mul hhi hkn
        apply overflowCheck_ne _ hnf
        apply mem_of_between m1 m2
        · have := hv.1; nlinarith [hacc.1]
        · have := hv.2; nlinarith [hacc.2]

theorem sumC_s3 (maxC : Option ℕ) (e : IExpr) (E C : AEnv) (hwf : WFI e) :
    ∀ (xs : List Cand) (acc : ℤ) (k : ℕ) {er : PErr}, sumC e acc xs = .error er → AllIn E xs →
      SumIn (absI E e).v k acc → (∀ n, maxC = some n → k + xs.length ≤ n) →
      FlaggedP er (aggChecks maxC E C (.sum e))
  | [], acc, k, er, h, _, _, _ => by simp [sumC] at h
  | x :: xs, acc, k, er, h, hx, hacc, hn => by
    have hx0 := hx x (List.mem_cons_self ..)
    have hxs : AllIn E xs := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    simp only [sumC] at h
    cases hv : evalI x.ρ e with
    | error e' =>
      rw [hv] at h; cases h
      exact flagged_mono (flagI hx0.2 hwf hx0.1 hv) (fun c hc => List.mem_append_left _ hc)
    | ok v =>
      rw [hv] at h; simp only at h
      have hm := (valI hx0.2 hwf hx0.1 hv).2
      split_ifs at h with hfit
      · apply sumC_s3 maxC e E C hwf xs (acc + v) (k + 1) h hxs
        · cases hX : (absI E e).v with
          | bot => rw [hX] at hm; exact hm.elim
          | I lo hi =>
            rw [hX] at hm hacc
            simp only [SumIn] at hacc ⊢
            push_cast
            constructor <;> nlinarith [hm.1, hm.2, hacc.1, hacc.2]
        · intro n hn'; have := hn n hn'; simp at this; omega
      · cases h
        obtain ⟨F, rfl⟩ := inEnv_some hx0.1
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_⟩
        exact sumStatus_ne hacc hm hfit (fun n hn' => by have := hn n hn'; simp at this; omega)

theorem foldExt_s3 (pick : ℤ → ℤ → ℤ) (e : IExpr) (E : AEnv) (hwf : WFI e) :
    ∀ (xs : List Cand) (acc : ℤ) {er : PErr}, foldExt pick e acc xs = .error er → AllIn E xs →
      FlaggedP er (absI E e).checks
  | [], acc, er, h, _ => by simp [foldExt] at h
  | x :: xs, acc, er, h, hx => by
    have hx0 := hx x (List.mem_cons_self ..)
    simp only [foldExt] at h
    cases hv : evalI x.ρ e with
    | error e' => rw [hv] at h; cases h; exact flagI hx0.2 hwf hx0.1 hv
    | ok v =>
      rw [hv] at h
      exact foldExt_s3 pick e E hwf xs _ h (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem extremeC_s3 (pick : ℤ → ℤ → ℤ) (σ : Valuation) (hσd : σ.DrawOK) (e d : IExpr) (E C : AEnv)
    (he : WFI e) (hdw : WFI d) (hC : InEnv σ C) (xs : List Cand) {er : PErr}
    (h : extremeC pick σ e d xs = .error er) (hx : AllIn E xs) :
    FlaggedP er ((absI E e).checks ++ (absI C d).checks) := by
  cases xs with
  | nil =>
    simp only [extremeC, liftP] at h
    cases hv : evalI σ d with
    | error e' =>
      rw [hv] at h; cases h
      exact flagged_mono (flagI hσd hdw hC hv) (fun c hc => List.mem_append_right _ hc)
    | ok v => rw [hv] at h; cases h
  | cons x xs =>
    have hx0 := hx x (List.mem_cons_self ..)
    simp only [extremeC] at h
    cases hv : evalI x.ρ e with
    | error e' =>
      rw [hv] at h; cases h
      exact flagged_mono (flagI hx0.2 he hx0.1 hv) (fun c hc => List.mem_append_left _ hc)
    | ok v =>
      rw [hv] at h
      exact flaggedP_mono (foldExt_s3 pick e E he xs v h (fun y hy => hx y (List.mem_cons_of_mem _ hy)))
        (fun c hc => List.mem_append_left _ hc)

theorem aggC_s3 (maxC : Option ℕ) (σ : Valuation) (hσd : σ.DrawOK) (E C : AEnv) (hC : InEnv σ C)
    (g : Agg) (hwf : g.WF) (xs : List Cand) (hx : AllIn E xs)
    (hn : ∀ n, maxC = some n → xs.length ≤ n) {er : PErr} (h : aggC σ g xs = .error er) :
    FlaggedP er (aggChecks maxC E C g) := by
  cases g with
  | count => simp [aggC] at h
  | sum e =>
    apply sumC_s3 maxC e E C hwf xs 0 0 h hx
    · cases hX : (absI E e).v <;> simp [SumIn]
    · intro n hn'; simpa using hn n hn'
  | minOr e d => exact extremeC_s3 _ σ hσd e d E C hwf.1 hwf.2 hC xs h hx
  | maxOr e d => exact extremeC_s3 _ σ hσd e d E C hwf.1 hwf.2 hC xs h hx

/-! ## S3 -/

/-- The hypotheses S3 needs of the candidates it reaches: each lies in the
candidate environment, its draws meet their contract, and every `if_`
condition has the value it has under the snapshot (A7). -/
def Reach (σ : Valuation) (conds : List BExpr) (E : AEnv) (xs : List Cand) : Prop :=
  ∀ y ∈ xs, InEnv y.ρ E ∧ y.ρ.DrawOK ∧ ∀ k ∈ conds, evalB y.ρ k = evalB σ k

theorem reach_allIn {σ : Valuation} {cs : List BExpr} {E : AEnv} {xs : List Cand}
    (h : Reach σ cs E xs) : AllIn E xs := fun y hy => ⟨(h y hy).1, (h y hy).2.1⟩

/-- **S3.** For a well-formed policy, every evaluation whose snapshot lies in
the context environment and whose candidates lie in the candidate
environment either succeeds with its output candidates in the output
environment and its snapshot in the output context environment, or fails
with an error whose kind is flagged (not `Impossible`) among the walk's
checks. -/
theorem s3 (maxC : Option ℕ) (σ : Valuation) (hσd : σ.DrawOK) :
    ∀ {a b : Ty} (p : Pol a b) (x : a.denote) (E C : AEnv), p.WF → InEnv σ C →
      Reach σ p.conds E (cands x) → (∀ n, maxC = some n → Bounded n x) →
      ResP σ (run σ p x) (walk maxC p E C)
  | _, _, .id, x, E, C, _, hC, hx, _ => ⟨fun y hy => (hx y hy).1, hC⟩
  | _, _, .seq p q, x, E, C, hw, hC, hx, hb => by
    have ih1 := s3 maxC σ hσd p x E C hw.1 hC
      (fun y hy => ⟨(hx y hy).1, (hx y hy).2.1,
        fun k hk => (hx y hy).2.2 k (List.mem_append_left _ hk)⟩) hb
    simp only [run, walk]
    cases hp : run σ p x with
    | error e =>
      rw [hp] at ih1
      exact flaggedP_mono ih1 (fun c hc => List.mem_append_left _ hc)
    | ok y =>
      rw [hp] at ih1
      obtain ⟨i1, i2⟩ := ih1
      obtain ⟨sub, bnd⟩ := run_sub σ p x hp
      have ih2 := s3 maxC σ hσd q y _ _ hw.2 i2
        (fun z hz => ⟨i1 z hz, (hx z (sub z hz)).2.1,
          fun k hk => (hx z (sub z hz)).2.2 k (List.mem_append_right _ hk)⟩)
        (fun n hn => bnd n (hb n hn))
      simp only
      cases hq : run σ q y with
      | error e =>
        rw [hq] at ih2
        exact flaggedP_mono ih2 (fun c hc => List.mem_append_right _ hc)
      | ok z => rw [hq] at ih2; exact ih2
  | _, _, .filter e, x, E, C, hw, hC, hx, _ => by
    simp only [run, walk, liftP]
    cases hf : filterC e x with
    | error er =>
      obtain ⟨y, hy, he⟩ := filterC_err e hf
      exact flagB (hx y hy).2.1 hw (hx y hy).1 he
    | ok ys =>
      refine ⟨fun y hy => ?_, hC⟩
      have hy' : y ∈ x.filter (holds e) := by rw [← filterC_ok e hf]; exact hy
      rw [List.mem_filter] at hy'
      have hyx := hx y hy'.1
      have ht : evalB y.ρ e = .ok true := by
        have := hy'.2; simp only [holds] at this; split at this <;> simp_all
      exact assumeSound hyx.2.1 e E true hw hyx.1 ht
  | _, _, .rank ks, x, E, C, hw, hC, hx, _ => by
    simp only [run, walk, liftP]
    cases hr : rankC ks x with
    | error er =>
      unfold rankC at hr
      cases hk : keyed ks x with
      | error e' =>
        rw [hk] at hr; cases hr
        obtain ⟨y, hy, k, hkm, he⟩ := keyed_err ks hk
        refine flagged_mono (flagQ (hx y hy).2.1 (hw k hkm) (hx y hy).1 he) ?_
        intro c hc; simp only [keyChecks, List.mem_flatMap]; exact ⟨k, hkm, hc⟩
      | ok l => rw [hk] at hr; cases hr
    | ok ys =>
      have := rankC_perm hr
      exact ⟨fun y hy => (hx y (this.subset hy)).1, hC⟩
  | _, _, .take k, x, E, C, hw, hC, hx, _ => by
    simp only [run, walk, takeC, Pol.WF] at hw ⊢
    rw [ite_eq_right (not_lt.2 hw)]
    exact ⟨fun y hy => (hx y (List.mem_of_mem_take hy)).1, hC⟩
  | _, _, .best ks, x, E, C, hw, hC, hx, _ => by
    simp only [run, walk, liftP]
    cases hr : bestC ks x with
    | error er =>
      unfold bestC at hr
      cases hk : keyed ks x with
      | error e' =>
        rw [hk] at hr; cases hr
        obtain ⟨y, hy, k, hkm, he⟩ := keyed_err ks hk
        refine flagged_mono (flagQ (hx y hy).2.1 (hw k hkm) (hx y hy).1 he) ?_
        intro c hc; simp only [keyChecks, List.mem_flatMap]; exact ⟨k, hkm, hc⟩
      | ok l => rw [hk] at hr; cases hr
    | ok ys =>
      have := (bestC_sublen hr).1
      exact ⟨fun y hy => (hx y (this y hy)).1, hC⟩
  | _, _, .greedy cost budget, x, E, C, hw, hC, hx, _ => by
    simp only [run, walk, greedyC]
    cases hb : evalI σ budget with
    | error er =>
      exact flagged_mono (nonneg_err hσd hw.2 hC hb) (fun c hc => List.mem_append_left _ hc)
    | ok b =>
      simp only
      split_ifs with hneg
      · exact flagged_mono (nonneg_neg hσd hw.2 hC hb hneg)
          (fun c hc => List.mem_append_left _ hc)
      · cases hs : greedyScan cost b x with
        | error e =>
          exact flaggedP_mono (greedyScan_s3 cost E hw.1 hs (reach_allIn hx))
            (fun c hc => List.mem_append_right _ hc)
        | ok t =>
          obtain ⟨r, sl, d⟩ := t
          have hsub : sl.Sublist x := (greedyScan_ok cost hs (by omega)).2.2.2.1
          exact ⟨fun y hy => (hx y (hsub.subset hy)).1, hC⟩
  | _, _, .pack rs, x, E, C, hw, hC, hx, _ => by
    obtain ⟨hne, hnd, hrs⟩ := hw
    simp only [run, walk, packC]
    cases hl : evalLimits σ rs with
    | error er =>
      obtain ⟨r, hr, he⟩ := evalLimits_err σ hl
      exact flagged_mono (nonneg_err hσd (hrs r hr).2 hC he) (mem_packChecks hr).1
    | ok bs =>
      simp only
      have h1 : rs.map Res.name ≠ [] := by simpa using hne
      rw [ite_eq_right h1, ite_eq_right (not_not.2 hnd)]
      cases hf : bs.find? (· < 0) with
      | some b =>
        obtain ⟨hbm, hneg⟩ := find?_neg hf
        obtain ⟨r, hr, he⟩ := evalLimits_mem σ hl b hbm
        exact flagged_mono (nonneg_neg hσd (hrs r hr).2 hC he hneg) (mem_packChecks hr).1
      | none =>
        simp only
        cases hs : packScan (rs.map Res.name) rs bs x with
        | error e => exact packScan_s3 _ rs E C hrs hs (reach_allIn hx)
        | ok t =>
          obtain ⟨r, sl, d⟩ := t
          have hsub := (packScan_ok _ rs hs (by simp) (evalLimits_length σ hl)
            (getD_nonneg (nonneg_of_find? hf))).2.2.2.2
          exact ⟨fun y hy => (hx y (hsub.subset hy)).1, hC⟩
  | _, _, .ite c p q, x, E, C, hw, hC, hx, hb => by
    obtain ⟨hwc, hwp, hwq⟩ := hw
    simp only [run, walk]
    cases hc : evalB σ c with
    | error er =>
      exact flagged_mono (flagB hσd hwc hC hc)
        (fun d hd => List.mem_append_left _ (List.mem_append_left _ hd))
    | ok v =>
      have hreach : ∀ y ∈ cands x, evalB y.ρ c = .ok v := fun y hy =>
        ((hx y hy).2.2 c (List.mem_cons_self ..)).trans hc
      cases v with
      | true =>
        have ih := s3 maxC σ hσd p x (assume E c true) (assume C c true) hwp
          (assumeSound hσd c C true hwc hC hc)
          (fun y hy => ⟨assumeSound (hx y hy).2.1 c E true hwc (hx y hy).1 (hreach y hy),
            (hx y hy).2.1, fun k hk => (hx y hy).2.2 k
              (List.mem_cons_of_mem _ (List.mem_append_left _ hk))⟩) hb
        cases hr : run σ p x with
        | error e =>
          rw [hr] at ih
          exact flaggedP_mono ih
            (fun d hd => List.mem_append_left _ (List.mem_append_right _ hd))
        | ok y =>
          rw [hr] at ih
          exact ⟨fun z hz => inEnv_join (Or.inl (ih.1 z hz)), inEnv_join (Or.inl ih.2)⟩
      | false =>
        have ih := s3 maxC σ hσd q x (assume E c false) (assume C c false) hwq
          (assumeSound hσd c C false hwc hC hc)
          (fun y hy => ⟨assumeSound (hx y hy).2.1 c E false hwc (hx y hy).1 (hreach y hy),
            (hx y hy).2.1, fun k hk => (hx y hy).2.2 k
              (List.mem_cons_of_mem _ (List.mem_append_right _ hk))⟩) hb
        cases hr : run σ q x with
        | error e =>
          rw [hr] at ih
          exact flaggedP_mono ih (fun d hd => List.mem_append_right _ hd)
        | ok y =>
          rw [hr] at ih
          exact ⟨fun z hz => inEnv_join (Or.inr (ih.1 z hz)), inEnv_join (Or.inr ih.2)⟩
  | _, _, .both p q, x, E, C, hw, hC, hx, hb => by
    have ih1 := s3 maxC σ hσd p x E C hw.1 hC
      (fun y hy => ⟨(hx y hy).1, (hx y hy).2.1,
        fun k hk => (hx y hy).2.2 k (List.mem_append_left _ hk)⟩) hb
    have ih2 := s3 maxC σ hσd q x E C hw.2 hC
      (fun y hy => ⟨(hx y hy).1, (hx y hy).2.1,
        fun k hk => (hx y hy).2.2 k (List.mem_append_right _ hk)⟩) hb
    simp only [run, walk]
    cases hp : run σ p x with
    | error e =>
      rw [hp] at ih1
      exact flaggedP_mono ih1 (fun c hc => List.mem_append_left _ hc)
    | ok y =>
      rw [hp] at ih1
      simp only
      cases hq : run σ q x with
      | error e =>
        rw [hq] at ih2
        exact flaggedP_mono ih2 (fun c hc => List.mem_append_right _ hc)
      | ok z =>
        rw [hq] at ih2
        refine ⟨fun c hc => ?_, inEnv_join (Or.inl ih1.2)⟩
        rcases List.mem_append.1 hc with hc | hc
        · exact inEnv_join (Or.inl (ih1.1 c hc))
        · exact inEnv_join (Or.inr (ih2.1 c hc))
  | _, _, .fst, (x₁, x₂), E, C, _, hC, hx, _ =>
    ⟨fun y hy => (hx y (List.mem_append_left _ hy)).1, hC⟩
  | _, _, .snd, (x₁, x₂), E, C, _, hC, hx, _ =>
    ⟨fun y hy => (hx y (List.mem_append_right _ hy)).1, hC⟩
  | _, _, .guard p, x, E, C, hw, hC, hx, _ => by
    simp only [run, walk]
    cases hv : violations p x with
    | error er =>
      obtain ⟨y, hy, he⟩ := violations_err p hv
      exact flagB (hx y hy).2.1 hw (hx y hy).1 he
    | ok vs =>
      cases vs with
      | nil => exact ⟨fun y hy => (hx y hy).1, hC⟩
      | cons w ws => exact ⟨fun y hy => by simp [cands] at hy, hC⟩
  | _, _, .accept, x, E, C, _, hC, hx, _ => ⟨fun y hy => (hx y hy).1, hC⟩
  | _, _, .reject _, x, E, C, _, hC, _, _ => ⟨fun y hy => by simp [cands] at hy, hC⟩
  | _, _, .compute e, x, E, C, hw, hC, _, _ => by
    simp only [run, walk, liftP]
    cases he : evalI σ e with
    | error er => exact flagI hσd hw hC he
    | ok v => exact ⟨fun y hy => by simp [cands] at hy, hC⟩
  | _, _, .aggregate m g, x, E, C, hw, hC, hx, hb => by
    simp only [run, walk]
    cases ha : aggC σ g (m.get x) with
    | error er =>
      exact aggC_s3 maxC σ hσd E C hC g hw _
        (fun y hy => ⟨(hx y (members_sub m x y hy)).1, (hx y (members_sub m x y hy)).2.1⟩)
        (fun n hn => members_bounded m x (hb n hn)) ha
    | ok v => exact ⟨fun y hy => by simp [cands] at hy, hC⟩
  | _, _, .require m g op k, x, E, C, hw, hC, hx, hb => by
    simp only [run, walk]
    cases ha : aggC σ g (m.get x) with
    | error er =>
      exact flaggedP_mono (aggC_s3 maxC σ hσd E C hC g hw.1 _
        (fun y hy => ⟨(hx y (members_sub m x y hy)).1, (hx y (members_sub m x y hy)).2.1⟩)
        (fun n hn => members_bounded m x (hb n hn)) ha) (fun c hc => List.mem_append_left _ hc)
    | ok v =>
      simp only
      cases hk : evalI σ k with
      | error er =>
        exact flagged_mono (flagI hσd hw.2 hC hk) (fun c hc => List.mem_append_right _ hc)
      | ok bnd =>
        simp only
        split_ifs
        · exact ⟨fun y hy => (hx y hy).1, hC⟩
        · exact ⟨fun y hy => by simp [cands] at hy, hC⟩

/-- **V1 for policies (proven safe).** If no check of the walk is flagged
under the contracts, a well-formed policy evaluates without failure on every
input whose snapshot and candidates satisfy the contracts (and S3's other
hypotheses). -/
theorem v1_policy (maxC : Option ℕ) (contracts : Key → Option Contract) {a b : Ty} (p : Pol a b)
    (hwf : p.WF)
    (hsafe : ∀ c ∈ (walk maxC p (topEnv contracts) (topEnv contracts)).checks,
      c.status = .impossible)
    (σ : Valuation) (hσd : σ.DrawOK) (hσ : Admissible contracts σ) (x : a.denote)
    (hx : Reach σ p.conds (topEnv contracts) (cands x)) (hb : ∀ n, maxC = some n → Bounded n x) :
    ∃ y, run σ p x = .ok y := by
  have h := s3 maxC σ hσd p x _ _ hwf hσ hx hb
  cases hr : run σ p x with
  | ok y => exact ⟨y, rfl⟩
  | error e =>
    rw [hr] at h
    exfalso
    cases e <;> simp only [ResP, FlaggedP] at h <;>
      (obtain ⟨c, hc, -, hne⟩ := h; exact hne (hsafe c hc))

/-! ## The single-environment walk is unsound (counterexample C18)

`walk1` is the analysis as it was before M4: one environment for candidate
and context sites alike, so a filter's refinement reaches context
expressions. -/

def walk1 (maxC : Option ℕ) : {a b : Ty} → Pol a b → AEnv → AEnv × List Check
  | _, _, .id, E => (E, [])
  | _, _, .seq p q, E =>
    let w₁ := walk1 maxC p E
    let w₂ := walk1 maxC q w₁.1
    (w₂.1, w₁.2 ++ w₂.2)
  | _, _, .filter e, E => (assume E e true, (absB E e).checks)
  | _, _, .rank ks, E => (E, keyChecks E ks)
  | _, _, .take _, E => (E, [])
  | _, _, .best ks, E => (E, keyChecks E ks)
  | _, _, .greedy cost budget, E =>
    (E, nonnegChecks E budget .negBudget ++ nonnegChecks E cost .negCost)
  | _, _, .pack rs, E => (E, packChecks E E rs)
  | _, _, .ite c p q, E =>
    let w₁ := walk1 maxC p (assume E c true)
    let w₂ := walk1 maxC q (assume E c false)
    (joinEnv w₁.1 w₂.1, (absB E c).checks ++ w₁.2 ++ w₂.2)
  | _, _, .both p q, E =>
    let w₁ := walk1 maxC p E
    let w₂ := walk1 maxC q E
    (joinEnv w₁.1 w₂.1, w₁.2 ++ w₂.2)
  | _, _, .fst, E => (E, [])
  | _, _, .snd, E => (E, [])
  | _, _, .guard p, E => (E, (absB E p).checks)
  | _, _, .accept, E => (E, [])
  | _, _, .reject _, E => (E, [])
  | _, _, .compute e, E => (E, (absI E e).checks)
  | _, _, .aggregate _ g, E => (E, aggChecks maxC E E g)
  | _, _, .require _ g _ k, E => (E, aggChecks maxC E E g ++ (absI E k).checks)

/-- `cap ∈ [0, max_int]`, never missing. -/
def capContracts : Key → Option Contract :=
  fun k => if k = ("cap", .int) then some ⟨some (0, maxI), false⟩ else none

/-- `filter (cap ≤ 10) >>> compute (cap + (max_int − 10))`. -/
def c18 : Pol .set .int :=
  .seq (.filter (.cmp .le (.feat "cap") (.lit 10)))
    (.compute (.arith .add (.feat "cap") (.lit (maxI - 10))))

/-- `filter (cap ≤ 10) >>> min_of e ~if_empty:(cap + (max_int − 10))`. -/
def c18' : Pol .set .int :=
  .seq (.filter (.cmp .le (.feat "cap") (.lit 10)))
    (.aggregate .ofSet (.minOr (.lit 0) (.arith .add (.feat "cap") (.lit (maxI - 10)))))

/-- The snapshot `cap = max_int`. -/
def capMax : Valuation := ⟨fun f => if f = "cap" then some maxI else none, fun _ => none, fun _ _ _ => 0⟩

theorem capMax_admissible : Admissible capContracts capMax := by
  rintro ⟨f, ty⟩
  by_cases hf : f = "cap"
  · subst hf
    cases ty <;> simp [FactOK, FactOKI, FactOKB, capContracts, Contract.fact, capMax,
      Fits, minI, maxI, ofWide, mem]
  · cases ty <;> simp [FactOK, FactOKI, FactOKB, capContracts, Contract.fact, capMax, hf]

/-- **C18.** The single-environment analysis flags nothing in `c18` and
`c18'`: it would report them proven safe. -/
theorem c18_old_safe :
    (∀ c ∈ (walk1 none c18 (topEnv capContracts)).2, c.status = .impossible) ∧
      ∀ c ∈ (walk1 none c18' (topEnv capContracts)).2, c.status = .impossible := by
  decide

/-- Yet both overflow, on the admissible snapshot `cap = max_int` with no
candidates: no candidate reached the filter, and the context expression is
evaluated anyway. -/
theorem c18_fails :
    run capMax c18 [] = .error (.expr .overflow) ∧ run capMax c18' [] = .error (.expr .overflow) :=
  ⟨rfl, rfl⟩

/-- The corrected walk flags the overflow in both. -/
theorem c18_flagged :
    Flagged .overflow (walk none c18 (topEnv capContracts) (topEnv capContracts)).checks ∧
      Flagged .overflow (walk none c18' (topEnv capContracts) (topEnv capContracts)).checks := by
  unfold Flagged; decide

end PolicyAlgebra
