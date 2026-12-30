import PolicyAlgebra.Policy

/-!
# M4 · Laws of the pure policy algebra

Specification: `docs/algebra-laws.md`, `docs/feasibility.md`,
`docs/multi-resource.md`. Each theorem is about the model in `Policy.lean`.

Candidate sets have distinct identities (`Candidate_set` checks it at
construction, and every collection is built from one by keeping a
subsequence or a permutation). Where a law depends on it, it is the
hypothesis `(xs.map Cand.id).Nodup`.
-/

namespace PolicyAlgebra

/-! ## Composition (A1, A2) -/

theorem a1_left (σ : Valuation) {a b : Ty} (p : Pol a b) (x : a.denote) :
    run σ (.seq .id p) x = run σ p x := rfl

theorem a1_right (σ : Valuation) {a b : Ty} (p : Pol a b) (x : a.denote) :
    run σ (.seq p .id) x = run σ p x := by
  simp only [run]; cases run σ p x <;> rfl

theorem a2 (σ : Valuation) {a b c d : Ty} (p : Pol a b) (q : Pol b c) (r : Pol c d)
    (x : a.denote) : run σ (.seq (.seq p q) r) x = run σ (.seq p (.seq q r)) x := by
  simp only [run]; cases run σ p x <;> rfl

/-! ## Filters (F1, F2) -/

theorem filterC_const (b : Bool) (xs : List Cand) :
    filterC (.lit b) xs = .ok (if b then xs else []) := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b <;> simp_all [filterC, evalB]

/-- **F1.** `filter true_ ≡ id`. -/
theorem f1 (σ : Valuation) (xs : List Cand) : run σ (.filter (.lit true)) xs = .ok xs := by
  simp [run, filterC_const, liftP]

/-- **F2.** `filter false_` returns the empty set (a success, not a failure). -/
theorem f2 (σ : Valuation) (xs : List Cand) : run σ (.filter (.lit false)) xs = .ok [] := by
  simp [run, filterC_const, liftP]

/-- The value of a predicate, as a Boolean test (`true` only for `ok true`). -/
def holds (p : BExpr) (x : Cand) : Bool :=
  match evalB x.ρ p with
  | .ok true => true
  | _ => false

/-- A filter that succeeds keeps exactly the candidates whose predicate is
true, in input order. -/
theorem filterC_ok (p : BExpr) :
    ∀ {xs ys : List Cand}, filterC p xs = .ok ys → ys = xs.filter (holds p)
  | [], ys, h => by simp [filterC] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [filterC] at h
    cases hx : evalB x.ρ p with
    | error e => rw [hx] at h; cases h
    | ok b =>
      rw [hx] at h
      cases hr : filterC p xs with
      | error e => rw [hr] at h; cases h
      | ok zs =>
        rw [hr] at h; cases h
        have ih := filterC_ok p hr
        cases b <;> simp [holds, hx, ih]

theorem filterC_sublist (p : BExpr) {xs ys : List Cand} (h : filterC p xs = .ok ys) :
    ys.Sublist xs := by
  rw [filterC_ok p h]; exact List.filter_sublist

/-! ## Ranking: a strict total order on distinct identities -/

theorem rkLe_iff (a b : List ℚ × Cand) : rkLe a b = true ↔ rk a ≤ rk b := by
  simp [rkLe]

theorem rkLe_trans (a b c : List ℚ × Cand) (h₁ : rkLe a b) (h₂ : rkLe b c) : rkLe a c := by
  rw [rkLe_iff] at *; exact le_trans h₁ h₂

theorem rkLe_total (a b : List ℚ × Cand) : (rkLe a b || rkLe b a) = true := by
  rcases le_total (rk a) (rk b) with h | h
  · simp [(rkLe_iff a b).2 h]
  · simp [(rkLe_iff b a).2 h]

/-- The order identifies a candidate: equal positions have equal identities. -/
theorem id_of_rk_eq {a b : List ℚ × Cand} (h : rk a = rk b) : a.2.id = b.2.id := by
  have := congrArg (fun z => (ofLex z).2) h
  simpa [rk] using this

/-- On a list with distinct identities the order is antisymmetric. -/
theorem rk_antisymm {l : List (List ℚ × Cand)} (hn : (l.map (·.2.id)).Nodup)
    {a b : List ℚ × Cand} (ha : a ∈ l) (hb : b ∈ l) (h₁ : rkLe a b) (h₂ : rkLe b a) : a = b := by
  rw [rkLe_iff] at h₁ h₂
  exact List.inj_on_of_nodup_map hn ha hb (id_of_rk_eq (le_antisymm h₁ h₂))

/-- `keyed` pairs each candidate with its keys, in set order. -/
theorem keyed_ok (ks : List RKey) :
    ∀ {xs : List Cand} {l : List (List ℚ × Cand)}, keyed ks xs = .ok l →
      l.map Prod.snd = xs ∧ ∀ q ∈ l, evalKeys q.2 ks = .ok q.1
  | [], l, h => by simp [keyed] at h; subst h; simp
  | x :: xs, l, h => by
    simp only [keyed] at h
    cases hx : evalKeys x ks with
    | error e => rw [hx] at h; cases h
    | ok k =>
      rw [hx] at h
      cases hr : keyed ks xs with
      | error e => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; cases h
        obtain ⟨h1, h2⟩ := keyed_ok ks hr
        refine ⟨by simp [h1], ?_⟩
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hx
        · exact h2 q hq

theorem keyed_nodup {ks : List RKey} {xs : List Cand} {l : List (List ℚ × Cand)}
    (h : keyed ks xs = .ok l) (hn : (xs.map Cand.id).Nodup) : (l.map (·.2.id)).Nodup := by
  have := (keyed_ok ks h).1
  have e : l.map (·.2.id) = xs.map Cand.id := by rw [← this, List.map_map]; rfl
  rw [e]; exact hn

/-- The keys of a candidate, when they evaluate. -/
def keyOf (ks : List RKey) (x : Cand) : List ℚ :=
  match evalKeys x ks with
  | .ok k => k
  | .error _ => []

theorem keyed_eq_map {ks : List RKey} {xs : List Cand} {l : List (List ℚ × Cand)}
    (h : keyed ks xs = .ok l) : l = xs.map fun x => (keyOf ks x, x) := by
  obtain ⟨h1, h2⟩ := keyed_ok ks h
  rw [← h1, List.map_map]
  conv_lhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro q hq
  simp [keyOf, h2 q hq]

/-- **Ranking is a permutation.** Every input candidate appears exactly once. -/
theorem rankC_perm {ks : List RKey} {xs ys : List Cand} (h : rankC ks xs = .ok ys) :
    ys.Perm xs := by
  unfold rankC at h
  cases hk : keyed ks xs with
  | error e => rw [hk] at h; cases h
  | ok l =>
    rw [hk] at h; cases h
    rw [← (keyed_ok ks hk).1]
    exact (List.mergeSort_perm l rkLe).map _

/-- **Ranking is sorted**: by the keys, then by identity. -/
theorem rankC_sorted (l : List (List ℚ × Cand)) : (l.mergeSort rkLe).Pairwise (fun a b => rk a ≤ rk b) := by
  have := List.pairwise_mergeSort rkLe_trans rkLe_total l
  exact this.imp fun h => (rkLe_iff _ _).1 h

/-- **R2 (deterministic tie-breaking).** On distinct identities, ranking does
not depend on the input order. -/
theorem r2 {ks : List RKey} {xs xs' ys ys' : List Cand} (hp : xs.Perm xs')
    (hn : (xs.map Cand.id).Nodup) (h : rankC ks xs = .ok ys) (h' : rankC ks xs' = .ok ys') :
    ys = ys' := by
  unfold rankC at h h'
  cases hk : keyed ks xs with
  | error e => rw [hk] at h; cases h
  | ok l =>
    cases hk' : keyed ks xs' with
    | error e => rw [hk'] at h'; cases h'
    | ok l' =>
      rw [hk] at h; rw [hk'] at h'; cases h; cases h'
      have hl : l.Perm l' := by
        rw [keyed_eq_map hk, keyed_eq_map hk']; exact hp.map _
      have hn' := keyed_nodup hk hn
      congr 1
      apply List.Perm.eq_of_pairwise (le := fun a b => rkLe a b = true)
      · intro a b ha hb h₁ h₂
        have ha' : a ∈ l := (List.mergeSort_perm l rkLe).subset ha
        have hb' : b ∈ l := hl.symm.subset ((List.mergeSort_perm l' rkLe).subset hb)
        exact rk_antisymm hn' ha' hb' h₁ h₂
      · exact List.pairwise_mergeSort rkLe_trans rkLe_total l
      · exact List.pairwise_mergeSort rkLe_trans rkLe_total l'
      · exact ((List.mergeSort_perm l rkLe).trans hl).trans (List.mergeSort_perm l' rkLe).symm

/-- `best`'s scan finds a least element, and keeps the first of equals. -/
theorem bestScan_some :
    ∀ (c : List ℚ × Cand) (l : List (List ℚ × Cand)),
      ∃ m, bestScan (some c) l = some m ∧ (m = c ∨ m ∈ l) ∧ rk m ≤ rk c ∧ ∀ y ∈ l, rk m ≤ rk y
  | c, [] => ⟨c, rfl, Or.inl rfl, le_rfl, by simp⟩
  | c, p :: ps => by
    simp only [bestScan]
    by_cases hcp : rk c ≤ rk p
    · simp only [hcp, ↓reduceIte]
      obtain ⟨m, hm, hmem, hmc, hall⟩ := bestScan_some c ps
      refine ⟨m, hm, ?_, hmc, ?_⟩
      · rcases hmem with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_trans hmc hcp
        · exact hall y hy
    · simp only [hcp, ↓reduceIte]
      have hpc : rk p ≤ rk c := le_of_lt (lt_of_not_ge hcp)
      obtain ⟨m, hm, hmem, hmp, hall⟩ := bestScan_some p ps
      refine ⟨m, hm, ?_, le_trans hmp hpc, ?_⟩
      · rcases hmem with h | h
        · exact Or.inr (h ▸ List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hmp
        · exact hall y hy

theorem bestScan_none (l : List (List ℚ × Cand)) :
    (l = [] ∧ bestScan none l = none) ∨
      ∃ m, bestScan none l = some m ∧ m ∈ l ∧ ∀ y ∈ l, rk m ≤ rk y := by
  cases l with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons p ps =>
    right
    obtain ⟨m, hm, hmem, hmp, hall⟩ := bestScan_some p ps
    refine ⟨m, hm, ?_, ?_⟩
    · rcases hmem with h | h
      · exact h ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ h
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hmp
      · exact hall y hy

/-- **R1.** `rank ks >>> take 1 ≡ best ks`, errors included, on distinct
identities. -/
theorem r1 (σ : Valuation) (ks : List RKey) (xs : List Cand) (hn : (xs.map Cand.id).Nodup) :
    run σ (.seq (.rank ks) (.take 1)) xs = run σ (.best ks) xs := by
  simp only [run, liftP, rankC, bestC]
  cases hk : keyed ks xs with
  | error e => rfl
  | ok l =>
    simp only [takeC]
    have hn' := keyed_nodup hk hn
    have hs := List.pairwise_mergeSort rkLe_trans rkLe_total l
    have hperm := List.mergeSort_perm l rkLe
    rcases bestScan_none l with ⟨rfl, hb⟩ | ⟨m, hb, hm, hall⟩
    · simp [hb]
    · rw [hb]
      cases hsl : l.mergeSort rkLe with
      | nil => rw [hsl] at hperm; exact absurd (hperm.symm.subset hm) (by simp)
      | cons h t =>
        rw [hsl] at hs hperm
        have hh : h ∈ l := hperm.subset (List.mem_cons_self ..)
        have h1 : rk m ≤ rk h := hall h hh
        have h2 : rk h ≤ rk m := by
          rcases List.mem_cons.1 (hperm.symm.subset hm) with e | e
          · rw [e]
          · exact (rkLe_iff _ _).1 (List.rel_of_pairwise_cons hs e)
        have := rk_antisymm hn' hh hm ((rkLe_iff _ _).2 h2) ((rkLe_iff _ _).2 h1)
        subst this
        simp

/-! ## Selections and verdicts (G1) -/

/-- `take k` (`k ≥ 0`) is the first `k` ranked candidates, or all of them. -/
theorem take_ok (σ : Valuation) {k : ℤ} (hk : 0 ≤ k) (xs : List Cand) :
    run σ (.take k) xs = .ok (xs.take k.toNat) := by
  simp [run, takeC, not_lt.2 hk]

theorem violations_ok (p : BExpr) :
    ∀ {xs : List Cand} {vs : List String}, violations p xs = .ok vs →
      vs = (xs.filter fun x => !holds p x).map Cand.id ∧
        ∀ x ∈ xs, evalB x.ρ p = .ok true ∨ evalB x.ρ p = .ok false
  | [], vs, h => by simp [violations] at h; subst h; simp
  | x :: xs, vs, h => by
    simp only [violations] at h
    cases hx : evalB x.ρ p with
    | error e => rw [hx] at h; cases h
    | ok b =>
      rw [hx] at h
      cases hr : violations p xs with
      | error e => rw [hr] at h; cases h
      | ok ws =>
        rw [hr] at h; cases h
        obtain ⟨h1, h2⟩ := violations_ok p hr
        refine ⟨?_, ?_⟩
        · cases b <;> simp [holds, hx, h1]
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · cases b <;> simp [hx]
          · exact h2 y hy

/-- **G1.** A guard returns its selection unchanged: `Accepted` iff every
candidate satisfies the predicate, and otherwise `Rejected` listing exactly
the violators, in order. It never searches for an alternative. -/
theorem g1 (σ : Valuation) (p : BExpr) (S : List Cand) (v : Verdict (List Cand))
    (h : run σ (.guard p) S = .ok v) :
    (v = .accepted S ∧ ∀ x ∈ S, evalB x.ρ p = .ok true) ∨
      (v = .rejected .guard ((S.filter fun x => !holds p x).map Cand.id) ∧
        (S.filter fun x => !holds p x) ≠ []) := by
  simp only [run] at h
  cases hv : violations p S with
  | error e => rw [hv] at h; cases h
  | ok vs =>
    rw [hv] at h
    obtain ⟨h1, h2⟩ := violations_ok p hv
    cases vs with
    | nil =>
      cases h
      left; refine ⟨rfl, fun x hx => ?_⟩
      have hf : x ∉ S.filter fun x => !holds p x := by
        intro hm
        have : (S.filter fun x => !holds p x).map Cand.id ≠ [] := by
          simp only [ne_eq, List.map_eq_nil_iff]; exact List.ne_nil_of_mem hm
        exact this h1.symm
      simp only [List.mem_filter, hx, true_and, Bool.not_eq_true'] at hf
      rcases h2 x hx with e | e
      · exact e
      · simp [holds, e] at hf
    | cons w ws =>
      cases h
      right
      refine ⟨by rw [h1], ?_⟩
      intro he; rw [he] at h1; simp at h1

/-! ## Greedy packing (`docs/feasibility.md`) -/

/-- The costs of the selected candidates, from the decision log. -/
def selCost : List (String × ADec) → ℤ
  | [] => 0
  | (_, .selected c) :: d => c + selCost d
  | (_, .skipped _ _) :: d => selCost d

theorem greedyScan_ok (cost : IExpr) :
    ∀ {rem : ℤ} {xs : List Cand} {r : ℤ} {s : List Cand} {d : List (String × ADec)},
      greedyScan cost rem xs = .ok (r, s, d) → 0 ≤ rem →
        0 ≤ r ∧ r ≤ rem ∧ rem - r = selCost d ∧ s.Sublist xs ∧ d.map Prod.fst = xs.map Cand.id
  | rem, [], r, s, d, h, h0 => by
    simp [greedyScan] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [selCost, h0]
  | rem, x :: xs, r, s, d, h, h0 => by
    simp only [greedyScan] at h
    cases hc : evalI x.ρ cost with
    | error e => rw [hc] at h; cases h
    | ok c =>
      rw [hc] at h
      simp only at h
      by_cases hneg : c < 0
      · rw [ite_eq_left hneg] at h; cases h
      · rw [ite_eq_right hneg] at h
        by_cases hle : c ≤ rem
        · rw [ite_eq_left hle] at h
          cases hs : greedyScan cost (rem - c) xs with
          | error e => rw [hs] at h; cases h
          | ok t =>
            obtain ⟨r', s', d'⟩ := t
            rw [hs] at h; cases h
            obtain ⟨a1, a2, a3, a4, a5⟩ := greedyScan_ok cost hs (by omega)
            refine ⟨a1, by omega, ?_, a4.cons_cons _, by simp [a5]⟩
            simp only [selCost]; omega
        · rw [ite_eq_right hle] at h
          cases hs : greedyScan cost rem xs with
          | error e => rw [hs] at h; cases h
          | ok t =>
            obtain ⟨r', s', d'⟩ := t
            rw [hs] at h; cases h
            obtain ⟨a1, a2, a3, a4, a5⟩ := greedyScan_ok cost hs h0
            exact ⟨a1, a2, by simp only [selCost]; exact a3, a4.cons _, by simp [a5]⟩

/-- **Greedy feasibility** (`docs/feasibility.md`): `0 ≤ used ≤ budget`,
`used + remaining = budget`, the selected costs sum to `used`, the selection
is a subsequence of the ranking, and there is one decision per candidate. -/
theorem greedy_feasible (σ : Valuation) (cost budget : IExpr) (xs : List Cand) (a : Alloc)
    (h : run σ (.greedy cost budget) xs = .ok a) :
    0 ≤ a.used ∧ a.used ≤ a.budget ∧ a.used + a.remaining = a.budget ∧
      a.used = selCost a.decisions ∧ a.selected.Sublist xs ∧
      a.decisions.map Prod.fst = xs.map Cand.id := by
  simp only [run, greedyC] at h
  cases hb : evalI σ budget with
  | error e => rw [hb] at h; cases h
  | ok b =>
    rw [hb] at h
    simp only at h
    by_cases hneg : b < 0
    · rw [ite_eq_left hneg] at h; cases h
    · rw [ite_eq_right hneg] at h
      cases hs : greedyScan cost b xs with
      | error e => rw [hs] at h; cases h
      | ok t =>
        obtain ⟨r, s, d⟩ := t
        rw [hs] at h; cases h
        obtain ⟨a1, a2, a3, a4, a5⟩ := greedyScan_ok cost hs (by omega)
        simp only [Alloc.used]
        exact ⟨by omega, by omega, by omega, a3, a4, a5⟩

/-! ## Multi-resource packing (MR1, MR2) -/

/-- The selected costs of resource `i`, from the decision log. -/
def colSum (i : ℕ) : List (String × PDec) → ℤ
  | [] => 0
  | (_, .selected cs) :: d => cs.getD i 0 + colSum i d
  | (_, .skipped _ _) :: d => colSum i d

theorem evalCosts_length (x : Cand) :
    ∀ {rs : List Res} {cs : List ℤ}, evalCosts x rs = .ok cs → cs.length = rs.length
  | [], cs, h => by simp [evalCosts] at h; subst h; rfl
  | r :: rs, cs, h => by
    simp only [evalCosts] at h
    cases h1 : evalI x.ρ r.demand with
    | error e => rw [h1] at h; cases h
    | ok c =>
      rw [h1] at h
      cases h2 : evalCosts x rs with
      | error e => rw [h2] at h; cases h
      | ok cs' => rw [h2] at h; cases h; simp [evalCosts_length x h2]

theorem evalLimits_length (σ : Valuation) :
    ∀ {rs : List Res} {bs : List ℤ}, evalLimits σ rs = .ok bs → bs.length = rs.length
  | [], bs, h => by simp [evalLimits] at h; subst h; rfl
  | r :: rs, bs, h => by
    simp only [evalLimits] at h
    cases h1 : evalI σ r.limit with
    | error e => rw [h1] at h; cases h
    | ok c =>
      rw [h1] at h
      cases h2 : evalLimits σ rs with
      | error e => rw [h2] at h; cases h
      | ok cs' => rw [h2] at h; cases h; simp [evalLimits_length σ h2]

theorem getD_nonneg : ∀ {cs : List ℤ}, (∀ c ∈ cs, 0 ≤ c) → ∀ i, 0 ≤ cs.getD i 0
  | [], _, i => by simp
  | c :: cs, h, 0 => by simpa using h c (List.mem_cons_self ..)
  | c :: cs, h, i + 1 => by
    simpa using getD_nonneg (fun d hd => h d (List.mem_cons_of_mem _ hd)) i

theorem nonneg_of_find? {cs : List ℤ} (h : cs.find? (· < 0) = none) : ∀ c ∈ cs, 0 ≤ c := by
  intro c hc
  have := List.find?_eq_none.1 h c hc
  simp only [decide_eq_true_eq, not_lt] at this
  exact this

theorem getD_zipWith_sub :
    ∀ {a b : List ℤ}, a.length = b.length → ∀ i,
      (List.zipWith (· - ·) a b).getD i 0 = a.getD i 0 - b.getD i 0
  | [], [], _, i => by simp
  | x :: a, y :: b, h, 0 => by simp
  | x :: a, y :: b, h, i + 1 => by
    simpa using getD_zipWith_sub (a := a) (b := b) (by simpa using h) i

theorem blocking_nil :
    ∀ {ns : List String} {cs rem : List ℤ}, ns.length = cs.length → cs.length = rem.length →
      blockingOf ns cs rem = [] → ∀ i, cs.getD i 0 ≤ rem.getD i 0
  | [], [], [], _, _, _, i => by simp
  | n :: ns, c :: cs, r :: rem, h1, h2, h, i => by
    simp only [blockingOf] at h
    by_cases hrc : r < c
    · rw [ite_eq_left hrc] at h; cases h
    · rw [ite_eq_right hrc] at h
      cases i with
      | zero => simpa using not_lt.1 hrc
      | succ i =>
        simpa using blocking_nil (by simpa using h1) (by simpa using h2) h i

theorem packScan_ok (names : List String) (rs : List Res) :
    ∀ {rem : List ℤ} {xs : List Cand} {r : List ℤ} {s : List Cand} {d : List (String × PDec)},
      packScan names rs rem xs = .ok (r, s, d) → names.length = rs.length →
        rem.length = rs.length → (∀ i, 0 ≤ rem.getD i 0) →
        r.length = rs.length ∧ (∀ i, 0 ≤ r.getD i 0) ∧ (∀ i, r.getD i 0 ≤ rem.getD i 0) ∧
          (∀ i, rem.getD i 0 - r.getD i 0 = colSum i d) ∧ s.Sublist xs
  | rem, [], r, s, d, h, _, hl, h0 => by
    simp [packScan] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hl, h0, fun _ => le_rfl, fun i => by simp [colSum], List.Sublist.slnil⟩
  | rem, x :: xs, r, s, d, h, hn, hl, h0 => by
    simp only [packScan] at h
    cases hc : evalCosts x rs with
    | error e => rw [hc] at h; cases h
    | ok cs =>
      rw [hc] at h
      simp only at h
      have hcl := evalCosts_length x hc
      cases hf : cs.find? (· < 0) with
      | some c => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        simp only at h
        have hcn := getD_nonneg (nonneg_of_find? hf)
        by_cases hb : blockingOf names cs rem = []
        · rw [ite_eq_left hb] at h
          cases hs : packScan names rs (List.zipWith (· - ·) rem cs) xs with
          | error e => rw [hs] at h; cases h
          | ok t =>
            obtain ⟨r', s', d'⟩ := t
            rw [hs] at h; cases h
            have hfit := blocking_nil (by omega) (by omega) hb
            have hz := getD_zipWith_sub (a := rem) (b := cs) (by omega)
            obtain ⟨a1, a2, a3, a4, a5⟩ := packScan_ok names rs hs hn
              (by simp [List.length_zipWith]; omega)
              (fun i => by rw [hz]; have := hfit i; omega)
            refine ⟨a1, a2, fun i => ?_, fun i => ?_, a5.cons_cons _⟩
            · have := a3 i; rw [hz] at this; have := hcn i; omega
            · have := a4 i; rw [hz] at this; simp only [colSum]; omega
        · rw [ite_eq_right hb] at h
          cases hs : packScan names rs rem xs with
          | error e => rw [hs] at h; cases h
          | ok t =>
            obtain ⟨r', s', d'⟩ := t
            rw [hs] at h; cases h
            obtain ⟨a1, a2, a3, a4, a5⟩ := packScan_ok names rs hs hn hl h0
            exact ⟨a1, a2, a3, fun i => by simp only [colSum]; exact a4 i, a5.cons _⟩

/-- **MR1 (feasibility).** Per resource `i`: `0 ≤ remaining ≤ budget`, and the
selected costs sum to `used = budget − remaining`. The selection is a
subsequence of the ranking. -/
theorem mr1 (σ : Valuation) (rs : List Res) (xs : List Cand) (P : Packing)
    (h : run σ (.pack rs) xs = .ok P) :
    (∀ i, 0 ≤ P.remaining.getD i 0 ∧ P.remaining.getD i 0 ≤ P.budgets.getD i 0 ∧
      P.budgets.getD i 0 - P.remaining.getD i 0 = colSum i P.decisions) ∧
      P.selected.Sublist xs := by
  simp only [run, packC] at h
  cases hb : evalLimits σ rs with
  | error e => rw [hb] at h; cases h
  | ok bs =>
    rw [hb] at h
    simp only at h
    split_ifs at h with h1 h2
    cases hf : bs.find? (· < 0) with
    | some b => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      simp only at h
      cases hs : packScan (rs.map Res.name) rs bs xs with
      | error e => rw [hs] at h; cases h
      | ok t =>
        obtain ⟨r, s, d⟩ := t
        rw [hs] at h; cases h
        obtain ⟨a1, a2, a3, a4, a5⟩ := packScan_ok _ rs hs (by simp)
          (evalLimits_length σ hb) (getD_nonneg (nonneg_of_find? hf))
        exact ⟨fun i => ⟨a2 i, a3 i, a4 i⟩, a5⟩

/-- A single-resource decision, as `pack` records it. -/
def toPDec (n : String) : String × ADec → String × PDec
  | (i, .selected c) => (i, .selected [c])
  | (i, .skipped c _) => (i, .skipped [c] [n])

theorem packScan_single (res : Res) :
    ∀ (rem : ℤ) (xs : List Cand),
      packScan [res.name] [res] [rem] xs =
        match greedyScan res.demand rem xs with
        | .error e => .error e
        | .ok (r, s, d) => .ok ([r], s, d.map (toPDec res.name))
  | rem, [] => rfl
  | rem, x :: xs => by
    simp only [packScan, greedyScan, evalCosts]
    cases hc : evalI x.ρ res.demand with
    | error e => rfl
    | ok c =>
      simp only
      by_cases hneg : c < 0
      · simp [hneg]
      · have hb : blockingOf [res.name] [c] [rem] = if rem < c then [res.name] else [] := by
          simp [blockingOf]
        simp only [List.find?_cons, hneg, ↓reduceIte, List.find?_nil, hb]
        by_cases hle : c ≤ rem
        · simp only [not_lt.2 hle, ↓reduceIte, hle, List.zipWith_cons_cons, List.zipWith_nil_right]
          rw [packScan_single res (rem - c) xs]
          cases greedyScan res.demand (rem - c) xs with
          | error e => rfl
          | ok t => obtain ⟨r, s, d⟩ := t; rfl
        · have hlt : rem < c := lt_of_not_ge hle
          simp only [hlt, ↓reduceIte, hle, reduceCtorEq]
          rw [packScan_single res rem xs]
          cases greedyScan res.demand rem xs with
          | error e => rfl
          | ok t => obtain ⟨r, s, d⟩ := t; rfl

/-- **MR2.** `pack [r]` decides exactly as `greedy_pack ~cost ~budget`, errors
included (≡): the same selection, `remaining`, and decisions. -/
theorem mr2 (σ : Valuation) (res : Res) (xs : List Cand) :
    run σ (.pack [res]) xs =
      match run σ (.greedy res.demand res.limit) xs with
      | .error e => .error e
      | .ok a => .ok ⟨[res.name], [a.budget], [a.remaining], a.selected,
          a.decisions.map (toPDec res.name)⟩ := by
  simp only [run, packC, greedyC, evalLimits]
  cases hb : evalI σ res.limit with
  | error e => rfl
  | ok b =>
    simp only [List.map_cons, List.map_nil, reduceCtorEq, not_false_eq_true,
      List.nodup_cons, List.not_mem_nil, List.nodup_nil, and_self, not_true_eq_false,
      ↓reduceIte, List.find?_cons, List.find?_nil]
    by_cases hneg : b < 0
    · simp [hneg]
    · simp only [hneg, ↓reduceIte]
      rw [packScan_single]
      cases greedyScan res.demand b xs with
      | error e => rfl
      | ok t => obtain ⟨r, s, d⟩ := t; rfl

/-! ## Conditionals and products (IF1–IF3, PR1, PR2) -/

theorem if1 (σ : Valuation) {a b : Ty} (p q : Pol a b) (x : a.denote) :
    run σ (.ite (.lit true) p q) x = run σ p x := rfl

theorem if2 (σ : Valuation) {a b : Ty} (p q : Pol a b) (x : a.denote) :
    run σ (.ite (.lit false) p q) x = run σ q x := rfl

/-- **IF3.** `if_ c P P ≡ P` when the condition evaluates. -/
theorem if3 (σ : Valuation) {a b : Ty} (c : BExpr) (p : Pol a b) (x : a.denote)
    (hc : ∃ v, evalB σ c = .ok v) : run σ (.ite c p p) x = run σ p x := by
  obtain ⟨v, hv⟩ := hc
  simp only [run, hv]; cases v <;> rfl

/-- **PR1.** `both P Q >>> fst_ ≡ P` when `Q` succeeds. -/
theorem pr1 (σ : Valuation) {a b c : Ty} (p : Pol a b) (q : Pol a c) (x : a.denote)
    (hq : ∃ z, run σ q x = .ok z) : run σ (.seq (.both p q) .fst) x = run σ p x := by
  obtain ⟨z, hz⟩ := hq
  simp only [run]
  cases run σ p x <;> simp [hz]

/-- **PR2.** `both P Q >>> snd_ ≡ Q` when `P` succeeds. -/
theorem pr2 (σ : Valuation) {a b c : Ty} (p : Pol a b) (q : Pol a c) (x : a.denote)
    (hp : ∃ y, run σ p x = .ok y) : run σ (.seq (.both p q) .snd) x = run σ q x := by
  obtain ⟨y, hy⟩ := hp
  simp only [run, hy]
  cases run σ q x <;> rfl

/-! ## Failure, rejection, empty selection and success

Four outcomes are kept apart (`docs/semantics.md`, *Verdicts*):
* **failure**: `.error e`, an evaluation error;
* **rejection**: `.ok (.rejected r vs)`, a successful evaluation that refuses;
* **empty selection**: `.ok []`, a successful evaluation that selects nothing;
* **success**: `.ok y` with candidates.
-/

/-- An evaluation failure, as opposed to an invalid parameter that
validation (`Check.policy`) rules out. -/
def PErr.IsEval : PErr → Prop
  | .invalid _ => False
  | _ => True

/-- `reject` is a success that refuses, never a failure. -/
theorem reject_succeeds (σ : Valuation) {a b : Ty} (r : String) (x : a.denote) :
    run σ (Pol.reject (b := b) r) x = .ok (.rejected (.reject r) []) := rfl

/-- A guard on the empty selection accepts it: nothing violates. -/
theorem guard_empty (σ : Valuation) (p : BExpr) : run σ (.guard p) [] = .ok (.accepted []) := rfl

/-- An empty selection is a success. -/
theorem best_empty (σ : Valuation) (ks : List RKey) : run σ (.best ks) [] = .ok [] := rfl

theorem take_empty (σ : Valuation) {k : ℤ} (hk : 0 ≤ k) : run σ (.take k) [] = .ok [] := by
  simp [take_ok σ hk]

/-- A rejection holds no candidates (`Outcome.of_verdict`: nothing selected). -/
theorem cands_rejected {t : Ty} (r : Reason) (vs : List String) :
    cands (t := .verdict t) (.rejected r vs) = [] := rfl

theorem greedyScan_err (cost : IExpr) :
    ∀ {rem : ℤ} {xs : List Cand} {e : PErr}, greedyScan cost rem xs = .error e → e.IsEval
  | rem, [], e, h => by simp [greedyScan] at h
  | rem, x :: xs, e, h => by
    simp only [greedyScan] at h
    cases hc : evalI x.ρ cost with
    | error e' => rw [hc] at h; cases h; trivial
    | ok c =>
      rw [hc] at h; simp only at h
      split_ifs at h
      · cases h; trivial
      · cases hs : greedyScan cost (rem - c) xs with
        | error e' => rw [hs] at h; cases h; exact greedyScan_err cost hs
        | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h
      · cases hs : greedyScan cost rem xs with
        | error e' => rw [hs] at h; cases h; exact greedyScan_err cost hs
        | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h

theorem packScan_err (names : List String) (rs : List Res) :
    ∀ {rem : List ℤ} {xs : List Cand} {e : PErr}, packScan names rs rem xs = .error e → e.IsEval
  | rem, [], e, h => by simp [packScan] at h
  | rem, x :: xs, e, h => by
    simp only [packScan] at h
    cases hc : evalCosts x rs with
    | error e' => rw [hc] at h; cases h; trivial
    | ok cs =>
      rw [hc] at h; simp only at h
      cases hf : cs.find? (· < 0) with
      | some c => rw [hf] at h; cases h; trivial
      | none =>
        rw [hf] at h; simp only at h
        split_ifs at h
        · cases hs : packScan names rs (List.zipWith (· - ·) rem cs) xs with
          | error e' => rw [hs] at h; cases h; exact packScan_err names rs hs
          | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h
        · cases hs : packScan names rs rem xs with
          | error e' => rw [hs] at h; cases h; exact packScan_err names rs hs
          | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h

theorem sumC_err (e : IExpr) :
    ∀ {acc : ℤ} {xs : List Cand} {er : PErr}, sumC e acc xs = .error er → er.IsEval
  | acc, [], er, h => by simp [sumC] at h
  | acc, x :: xs, er, h => by
    simp only [sumC] at h
    cases hv : evalI x.ρ e with
    | error e' => rw [hv] at h; cases h; trivial
    | ok v =>
      rw [hv] at h; simp only at h
      split_ifs at h
      · exact sumC_err e h
      · cases h; trivial

theorem foldExt_err (pick : ℤ → ℤ → ℤ) (e : IExpr) :
    ∀ {acc : ℤ} {xs : List Cand} {er : PErr}, foldExt pick e acc xs = .error er → er.IsEval
  | acc, [], er, h => by simp [foldExt] at h
  | acc, x :: xs, er, h => by
    simp only [foldExt] at h
    cases hv : evalI x.ρ e with
    | error e' => rw [hv] at h; cases h; trivial
    | ok v => rw [hv] at h; exact foldExt_err pick e h

theorem aggC_err (σ : Valuation) (g : Agg) (xs : List Cand) {er : PErr}
    (h : aggC σ g xs = .error er) : er.IsEval := by
  cases g with
  | count => simp [aggC] at h
  | sum e => exact sumC_err e h
  | minOr e d | maxOr e d =>
    simp only [aggC] at h
    cases xs with
    | nil =>
      simp only [extremeC, liftP] at h
      cases hd : evalI σ d with
      | error e' => rw [hd] at h; cases h; trivial
      | ok v => rw [hd] at h; cases h
    | cons x xs =>
      simp only [extremeC] at h
      cases hv : evalI x.ρ e with
      | error e' => rw [hv] at h; cases h; trivial
      | ok v => rw [hv] at h; exact foldExt_err _ e h

theorem liftP_err {α : Type} {r : Except Err α} {e : PErr} (h : liftP r = .error e) : e.IsEval := by
  cases r with
  | error e' => cases h; trivial
  | ok v => cases h

/-- **Validated policies fail only by evaluation.** For a well-formed policy
(non-negative counts, distinct resource names), every error is an evaluation
failure (`expr`, `negBudget`, `negCost`), never an invalid parameter. -/
theorem run_error_isEval (σ : Valuation) :
    ∀ {a b : Ty} (p : Pol a b) (x : a.denote) {e : PErr}, p.WF → run σ p x = .error e → e.IsEval
  | _, _, .id, x, e, _, h => by cases h
  | _, _, .seq p q, x, e, hw, h => by
    simp only [run] at h
    cases hp : run σ p x with
    | error e' => rw [hp] at h; cases h; exact run_error_isEval σ p x hw.1 hp
    | ok y => rw [hp] at h; exact run_error_isEval σ q y hw.2 h
  | _, _, .filter _, x, e, _, h => liftP_err h
  | _, _, .rank _, x, e, _, h => liftP_err h
  | _, _, .take k, x, e, hw, h => by
    simp only [run, takeC, Pol.WF] at h hw
    rw [ite_eq_right (not_lt.2 hw)] at h; cases h
  | _, _, .best _, x, e, _, h => liftP_err h
  | _, _, .greedy c b, x, e, _, h => by
    simp only [run, greedyC] at h
    cases hb : evalI σ b with
    | error e' => rw [hb] at h; cases h; trivial
    | ok v =>
      rw [hb] at h; simp only at h
      split_ifs at h
      · cases h; trivial
      · cases hs : greedyScan c v x with
        | error e' => rw [hs] at h; cases h; exact greedyScan_err c hs
        | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h
  | _, _, .pack rs, x, e, hw, h => by
    obtain ⟨hne, hnd, -⟩ := hw
    simp only [run, packC] at h
    cases hb : evalLimits σ rs with
    | error e' => rw [hb] at h; cases h; trivial
    | ok bs =>
      rw [hb] at h; simp only at h
      have h1 : rs.map Res.name ≠ [] := by simpa using hne
      rw [ite_eq_right h1, ite_eq_right (not_not.2 hnd)] at h
      cases hf : bs.find? (· < 0) with
      | some v => rw [hf] at h; cases h; trivial
      | none =>
        rw [hf] at h; simp only at h
        cases hs : packScan (rs.map Res.name) rs bs x with
        | error e' => rw [hs] at h; cases h; exact packScan_err _ rs hs
        | ok t => obtain ⟨_, _, _⟩ := t; rw [hs] at h; cases h
  | _, _, .ite c p q, x, e, hw, h => by
    simp only [run] at h
    cases hc : evalB σ c with
    | error e' => rw [hc] at h; cases h; trivial
    | ok v =>
      rw [hc] at h
      cases v
      · exact run_error_isEval σ q x hw.2.2 h
      · exact run_error_isEval σ p x hw.2.1 h
  | _, _, .both p q, x, e, hw, h => by
    simp only [run] at h
    cases hp : run σ p x with
    | error e' => rw [hp] at h; cases h; exact run_error_isEval σ p x hw.1 hp
    | ok y =>
      rw [hp] at h; simp only at h
      cases hq : run σ q x with
      | error e' => rw [hq] at h; cases h; exact run_error_isEval σ q x hw.2 hq
      | ok z => rw [hq] at h; cases h
  | _, _, .fst, x, e, _, h => by cases h
  | _, _, .snd, x, e, _, h => by cases h
  | _, _, .guard p, x, e, _, h => by
    simp only [run] at h
    cases hv : violations p x with
    | error e' => rw [hv] at h; cases h; trivial
    | ok vs => rw [hv] at h; cases vs <;> cases h
  | _, _, .accept, x, e, _, h => by cases h
  | _, _, .reject _, x, e, _, h => by cases h
  | _, _, .compute _, x, e, _, h => liftP_err h
  | _, _, .aggregate m g, x, e, _, h => aggC_err σ g _ h
  | _, _, .require m g op k, x, e, _, h => by
    simp only [run] at h
    cases ha : aggC σ g (m.get x) with
    | error e' => rw [ha] at h; cases h; exact aggC_err σ g _ ha
    | ok v =>
      rw [ha] at h; simp only at h
      cases hk : evalI σ k with
      | error e' => rw [hk] at h; cases h; trivial
      | ok bnd => rw [hk] at h; simp only at h; split_ifs at h

end PolicyAlgebra
