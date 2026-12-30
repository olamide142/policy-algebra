import PolicyAlgebra.Transition

/-!
# M1 · Footprint lemmas L1–L2 and transition laws T1–T8

Specification: `docs/stateful-semantics.md` §2 and §5. Relations:

* `≡` is equality of results, errors included (`=` on `Except`);
* `≈s` is "one side succeeds iff the other does, with the same (or, for
  `all` reordering, an equivalent) delta". It is stated inline in each theorem
  as an `↔` between successes and a conclusion about the deltas.
-/

-- Theorems carry the section's decidability instances whether or not a
-- proof uses them; that is intended.
set_option linter.unusedSectionVars false

namespace PolicyAlgebra

open Delta

variable {S O M Cell Loc V Key E : Type} [DecidableEq Cell] [DecidableEq Loc]
variable (sys : Sys M Cell Loc V Key O)

local notation "Tx" => Tr S M O E Cell Loc V Key

section ExceptSimp
variable {ε ε' α β : Type}
@[simp] theorem ok_bind' (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
@[simp] theorem error_bind' (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f : Except ε β) = .error e := rfl
@[simp] theorem mapError_ok' (f : ε → ε') (a : α) :
    (Except.ok a : Except ε α).mapError f = .ok a := rfl
@[simp] theorem mapError_error' (f : ε → ε') (e : ε) :
    (Except.error e : Except ε α).mapError f = .error (f e) := rfl
@[simp] theorem pure_ok' (a : α) : (pure a : Except ε α) = .ok a := rfl
@[simp] theorem map_ok' (f : α → β) (a : α) : (Except.ok a : Except ε α).map f = .ok (f a) := rfl
@[simp] theorem map_error' (f : α → β) (e : ε) :
    (Except.error e : Except ε α).map f = .error e := rfl
end ExceptSimp

/-! ## Helpers about `unionAll` and `deltas` -/

theorem foldl_union_ok {acc d : Delta Cell V} {ds : List (Delta Cell V)}
    (h : ds.foldlM (fun acc d => (union acc d).mapError (TErr.conflict (E := E))) acc = .ok d) :
    d = acc ++ ds.flatten := by
  induction ds generalizing acc with
  | nil => simpa [List.foldlM, pure, Except.pure, eq_comm] using h
  | cons x xs ih =>
    simp only [List.foldlM_cons] at h
    cases hu : union acc x with
    | error c => simp [hu, Except.mapError, bind, Except.bind] at h
    | ok a =>
      simp only [hu, Except.mapError, bind, Except.bind] at h
      rw [ih h, (union_ok_iff acc x a).mp hu |>.2]
      simp

theorem unionAll_ok {ds : List (Delta Cell V)} {d : Delta Cell V}
    (h : unionAll (E := E) ds = .ok d) : d = ds.flatten := by
  simpa using foldl_union_ok h

theorem unionAll_nil : unionAll (E := E) ([] : List (Delta Cell V)) = .ok [] := rfl

theorem unionAll_single (d : Delta Cell V) : unionAll (E := E) [d] = .ok d := by
  simp [unionAll, List.foldlM, d1_union_left]

theorem unionAll_pair (a b : Delta Cell V) :
    unionAll (E := E) [a, b] = (union a b).mapError TErr.conflict := by
  cases h : union a b <;> simp [unionAll, List.foldlM, d1_union_left, h]

theorem unionAll_triple (a b c : Delta Cell V) :
    unionAll (E := E) [a, b, c] =
      ((union a b).mapError TErr.conflict >>= fun ab => (union ab c).mapError TErr.conflict) := by
  cases h : union a b with
  | error x => simp [unionAll, List.foldlM, d1_union_left, h]
  | ok ab => cases h' : union ab c <;> simp [unionAll, List.foldlM, d1_union_left, h, h']

/-- `unionAll` of empty deltas is empty. -/
theorem unionAll_empties (n : ℕ) : unionAll (E := E) (List.replicate n ([] : Delta Cell V)) = .ok [] := by
  unfold unionAll
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.foldlM_cons, d1_union_left, mapError_ok', ok_bind']
    exact ih

theorem deltas_nil (env : Env S M O) : deltas sys ([] : List Tx) env = .ok [] := by
  rw [deltas]

theorem deltas_cons (t : Tx) (ts : List Tx) (env : Env S M O) :
    deltas sys (t :: ts) env =
      (delta sys t env >>= fun d => deltas sys ts env >>= fun ds => .ok (d :: ds)) := by
  rw [deltas]
  cases delta sys t env with
  | error x => rfl
  | ok d => cases deltas sys ts env <;> rfl

theorem delta_all (ts : List Tx) (env : Env S M O) :
    delta sys (.all ts) env = (deltas sys ts env >>= unionAll) := by
  rw [delta]; cases deltas sys ts env <;> rfl

theorem delta_seq (a b : Tx) (env : Env S M O) :
    delta sys (.seq a b) env =
      (delta sys a env >>= fun da =>
        delta sys b ⟨env.s, apply sys.L env.m da, env.o⟩ >>= fun db => .ok (override da db)) := by
  rw [delta]
  cases delta sys a env with
  | error x => rfl
  | ok da =>
    simp only [ok_bind']
    cases delta sys b ⟨env.s, apply sys.L env.m da, env.o⟩ <;> rfl

theorem delta_when (c : Reader S M O E Bool Loc) (t : Tx) (env : Env S M O) :
    delta sys (.when c t) env =
      match c.run env with
      | .error x => .error (.eval x)
      | .ok true => delta sys t env
      | .ok false => .ok [] := by
  rw [delta]; rfl

/-! ## Footprints -/

theorem agree_of_eq (F : FP Loc) (m : M) : Agree sys F m m := by
  cases F <;> simp [Agree]

theorem agree_union {F G : FP Loc} {m m' : M} (h : Agree sys (F.union G) m m') :
    Agree sys F m m' ∧ Agree sys G m m' := by
  cases F <;> cases G
  · simp only [FP.union, Agree] at h ⊢
    exact ⟨fun c hc => h c (List.mem_append_left _ hc), fun c hc => h c (List.mem_append_right _ hc)⟩
  all_goals (simp only [FP.union, Agree] at h; subst h
             exact ⟨agree_of_eq sys _ _, agree_of_eq sys _ _⟩)

theorem agree_apply {L : Lens M Cell V} (hL : LensLaws L)
    (hs : sys.L = L) {F : FP Loc} {m m' : M} (h : Agree sys F m m') (d : Delta Cell V) :
    Agree sys F (apply sys.L m d) (apply sys.L m' d) := by
  subst hs
  cases F with
  | within ls =>
    intro c hc
    rw [get_apply hL, get_apply hL, h c hc]
  | unbounded => simp only [Agree] at h ⊢; rw [h]

theorem mapM_eq_of_pointwise {α β : Type} (f g : α → Except E β) (l : List α)
    (h : ∀ x ∈ l, f x = g x) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

mutual
/-- **L1 (read soundness).** Under A2, a transition's result depends only on
the memory its read footprint names, errors included. -/
theorem l1 {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) :
    ∀ (t : Tx), AllSound sys t → ∀ s o m m', Agree sys (reads t) m m' →
      delta sys t ⟨s, m, o⟩ = delta sys t ⟨s, m', o⟩
  | .set c e, hA, s, o, m, m', h => by
      simp only [delta, reads] at h ⊢
      rw [hA s o m m' h]
  | .setEach T r e, hA, s, o, m, m', h => by
      simp only [delta, reads] at h ⊢
      congr 1
      apply mapM_eq_of_pointwise
      intro k _
      rw [show e k ⟨s, m, o⟩ = e k ⟨s, m', o⟩ from hA k s o m m' h]
  | .when c t, hA, s, o, m, m', h => by
      simp only [reads] at h
      obtain ⟨hc, ht⟩ := agree_union sys h
      rw [delta_when, delta_when, hA.1 s o m m' hc, l1 hL hs t hA.2 s o m m' ht]
  | .all ts, hA, s, o, m, m', h => by
      rw [delta_all, delta_all, l1List hL hs ts hA s o m m' h]
  | .seq a b, hA, s, o, m, m', h => by
      simp only [reads] at h
      obtain ⟨ha, hb⟩ := agree_union sys h
      rw [delta_seq, delta_seq, l1 hL hs a hA.1 s o m m' ha]
      cases delta sys a ⟨s, m', o⟩ with
      | error x => rfl
      | ok da =>
        simp only [bind, Except.bind]
        rw [l1 hL hs b hA.2 s o _ _ (agree_apply sys hL hs hb da)]

theorem l1List {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) :
    ∀ (ts : List Tx), AllSoundList sys ts → ∀ s o m m', Agree sys (readsList ts) m m' →
      deltas sys ts ⟨s, m, o⟩ = deltas sys ts ⟨s, m', o⟩
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, hA, s, o, m, m', h => by
      simp only [readsList] at h
      obtain ⟨ht, hts⟩ := agree_union sys h
      rw [deltas_cons, deltas_cons, l1 hL hs t hA.1 s o m m' ht,
        l1List hL hs ts hA.2 s o m m' hts]
end

theorem mapM_mem {α β : Type} {f : α → Except E β} {l : List α} {r : List β}
    (h : l.mapM f = .ok r) : ∀ y ∈ r, ∃ x ∈ l, f x = .ok y := by
  induction l generalizing r with
  | nil => simp [pure, Except.pure] at h; subst h; simp
  | cons x xs ih =>
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok b =>
      cases hxs : xs.mapM f with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok bs =>
        simp [hx, hxs, bind, Except.bind, pure, Except.pure] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨z, hz, hz'⟩ := ih hxs y hy
          exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩

mutual
/-- **L2 (write soundness).** Every cell a transition writes lies in a
location of its write footprint. -/
theorem l2 (hE : sys.EntryLoc) :
    ∀ (t : Tx) env d, delta sys t env = .ok d → ∀ c ∈ dom d, sys.loc c ∈ writes sys t
  | .set c e, env, d, h, c', hc' => by
      simp only [delta, liftE] at h
      cases he : e.run env with
      | error x => simp [he, Except.mapError, Except.map] at h
      | ok v =>
        simp [he, Except.mapError, Except.map] at h
        subst h
        simp [dom] at hc'
        simp [writes, hc']
  | .setEach T r e, env, d, h, c', hc' => by
      simp only [delta, liftE] at h
      cases hm : (sys.selected env.o).mapM
          (fun k => (e k env).map fun v => (sys.entry T k, v)) with
      | error x => simp [hm, Except.mapError] at h
      | ok ws =>
        simp [hm, Except.mapError] at h
        subst h
        obtain ⟨v, hv⟩ := mem_dom.mp hc'
        obtain ⟨k, -, hk⟩ := mapM_mem hm _ hv
        cases hek : e k env with
        | error x => simp [hek, Except.map] at hk
        | ok w =>
          simp [hek, Except.map] at hk
          rw [← hk.1]
          simp only [writes, List.mem_singleton]; exact hE T k
  | .when c t, env, d, h, c', hc' => by
      rw [delta_when] at h
      simp only [writes]
      cases hc : c.run env with
      | error x => simp [hc] at h
      | ok b =>
        cases b
        · simp [hc] at h; subst h; simp [dom] at hc'
        · simp only [hc] at h; exact l2 hE t env d h c' hc'
  | .all ts, env, d, h, c', hc' => by
      rw [delta_all] at h
      simp only [writes]
      cases hds : deltas sys ts env with
      | error x => simp [hds, bind, Except.bind] at h
      | ok ds =>
        simp only [hds, bind, Except.bind] at h
        rw [unionAll_ok h] at hc'
        obtain ⟨v, hv⟩ := mem_dom.mp hc'
        obtain ⟨d', hd', hv'⟩ := List.mem_flatten.mp hv
        exact l2List hE ts env ds hds d' hd' c' (mem_dom.mpr ⟨v, hv'⟩)
  | .seq a b, env, d, h, c', hc' => by
      rw [delta_seq] at h
      simp only [writes, List.mem_append]
      cases ha : delta sys a env with
      | error x => simp [ha, bind, Except.bind] at h
      | ok da =>
        cases hb : delta sys b ⟨env.s, apply sys.L env.m da, env.o⟩ with
        | error x => simp [ha, hb, bind, Except.bind] at h
        | ok db =>
          simp [ha, hb, bind, Except.bind] at h
          subst h
          rcases (dom_override da db c').mp hc' with h1 | h1
          · exact Or.inl (l2 hE a env da ha c' h1)
          · exact Or.inr (l2 hE b _ db hb c' h1)

theorem l2List (hE : sys.EntryLoc) :
    ∀ (ts : List Tx) env ds, deltas sys ts env = .ok ds →
      ∀ d ∈ ds, ∀ c ∈ dom d, sys.loc c ∈ writesList sys ts
  | [], env, ds, h, d, hd, c, hc => by
      simp [deltas] at h; subst h; simp at hd
  | t :: ts, env, ds, h, d, hd, c, hc => by
      rw [deltas_cons] at h
      simp only [writesList, List.mem_append]
      cases h1 : delta sys t env with
      | error x => simp [h1, bind, Except.bind] at h
      | ok d₁ =>
        cases h2 : deltas sys ts env with
        | error x => simp [h1, h2, bind, Except.bind] at h
        | ok ds' =>
          simp [h1, h2, bind, Except.bind] at h
          subst h
          rcases List.mem_cons.mp hd with rfl | hd
          · exact Or.inl (l2 hE t env _ h1 c hc)
          · exact Or.inr (l2List hE ts env ds' h2 d hd c hc)
end

/-! ## Transition laws -/

/-- **T1.** `all [t] = t`. -/
theorem t1_all (t : Tx) (env : Env S M O) : delta sys (.all [t]) env = delta sys t env := by
  rw [delta_all, deltas_cons]
  cases delta sys t env <;> simp [bind, Except.bind, deltas, unionAll_single]

/-- **T1.** `seq unchanged t = t`. -/
theorem t1_seq_left (t : Tx) (env : Env S M O) :
    delta sys (.seq (.all []) t) env = delta sys t env := by
  rw [delta_seq, delta_all]
  simp only [deltas, bind, Except.bind, unionAll_nil, apply_nil]
  cases delta sys t ⟨env.s, env.m, env.o⟩ <;> simp [d1_override_left]

/-- **T1.** `seq t unchanged = t`. -/
theorem t1_seq_right (t : Tx) (env : Env S M O) :
    delta sys (.seq t (.all [])) env = delta sys t env := by
  rw [delta_seq]
  cases delta sys t env <;> simp [bind, Except.bind, delta_all, deltas, unionAll_nil,
    d1_override_right]

/-- **T2.** `seq` is associative (≡), by D2 and D5. -/
theorem t2 {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (a b c : Tx)
    (env : Env S M O) :
    delta sys (.seq (.seq a b) c) env = delta sys (.seq a (.seq b c)) env := by
  subst hs
  simp only [delta_seq]
  cases ha : delta sys a env with
  | error x => rfl
  | ok da =>
    simp only [bind, Except.bind]
    cases hb : delta sys b ⟨env.s, apply sys.L env.m da, env.o⟩ with
    | error x => rfl
    | ok db =>
      simp only [d5 hL]
      cases delta sys c ⟨env.s, apply sys.L (apply sys.L env.m da) db, env.o⟩ with
      | error x => rfl
      | ok dc => simp [d2]

/-- **T3.** Nested `all` flattens: the same delta where both succeed, and
success on the same environments (≈s). Which error is reported may differ. -/
theorem t3 (a b c : Tx) (env : Env S M O) :
    ((∃ d, delta sys (.all [.all [a, b], c]) env = .ok d) ↔
      (∃ d, delta sys (.all [a, b, c]) env = .ok d)) ∧
    ∀ d₁ d₂, delta sys (.all [.all [a, b], c]) env = .ok d₁ →
      delta sys (.all [a, b, c]) env = .ok d₂ → d₁ = d₂ := by
  simp only [delta_all, deltas_cons, deltas_nil]
  cases ha : delta sys a env <;> cases hb : delta sys b env <;> cases hc : delta sys c env <;>
    simp [unionAll_pair, unionAll_triple]
  all_goals first
    | (intro d₁ d₂ e₁ e₂; rw [e₁] at e₂; cases e₂; rfl)
    | (intro x h; cases h)
    | (rename_i da db dc
       cases h1 : union da db <;> simp)

/-- **T4.** `all [a; b] ≈s all [b; a]`, with equivalent deltas (D3). -/
theorem t4 (a b : Tx) (env : Env S M O) :
    ((∃ d, delta sys (.all [a, b]) env = .ok d) ↔ (∃ d, delta sys (.all [b, a]) env = .ok d)) ∧
    ∀ d₁ d₂, delta sys (.all [a, b]) env = .ok d₁ →
      delta sys (.all [b, a]) env = .ok d₂ → Equiv d₁ d₂ := by
  simp only [delta_all, deltas_cons, deltas_nil]
  cases ha : delta sys a env <;> cases hb : delta sys b env <;>
    simp [bind, Except.bind, unionAll_pair, Except.mapError]
  rename_i da db
  constructor
  · constructor
    · rintro ⟨d, hd⟩
      cases hu : union da db with
      | error c => simp [hu] at hd
      | ok u =>
        obtain ⟨d', hd', -⟩ := d3_comm da db u hu
        exact ⟨d', by simp [hd']⟩
    · rintro ⟨d, hd⟩
      cases hu : union db da with
      | error c => simp [hu] at hd
      | ok u =>
        obtain ⟨d', hd', -⟩ := d3_comm db da u hu
        exact ⟨d', by simp [hd']⟩
  · intro d₁ d₂ h₁ h₂
    cases hu : union da db with
    | error c => simp [hu] at h₁
    | ok u =>
      cases hu' : union db da with
      | error c => simp [hu'] at h₂
      | ok u' =>
        simp [hu] at h₁; simp [hu'] at h₂
        subst h₁ h₂
        obtain ⟨d', hd', heq⟩ := d3_comm da db u hu
        rw [hu'] at hd'
        cases hd'
        exact heq

/-- The non-interference condition of T5: `disjoint(W(a), R(b) ∪ W(b))`. -/
def NonInterfering (a b : Tx) : Prop :=
  FP.Disjoint (.within (writes sys a)) ((reads b).union (.within (writes sys b)))

/-- **T5.** `seq a b ≡ all [a; b]` when `a` writes nothing `b` reads or writes
(L1, L2, D4). -/
theorem t5 {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (hE : sys.EntryLoc)
    (a b : Tx) (hb : AllSound sys b) (h : NonInterfering sys a b) (env : Env S M O) :
    delta sys (.seq a b) env = delta sys (.all [a, b]) env := by
  obtain ⟨s, m, o⟩ := env
  unfold NonInterfering at h
  cases hr : reads b with
  | unbounded => rw [hr] at h; simp [FP.union, FP.Disjoint] at h
  | within rb =>
    rw [hr] at h
    simp only [FP.union, FP.Disjoint, List.mem_append, not_or] at h
    rw [delta_seq, delta_all, deltas_cons, deltas_cons, deltas_nil]
    cases ha : delta sys a ⟨s, m, o⟩ with
    | error x => rfl
    | ok da =>
      simp only [bind, Except.bind]
      -- b reads no cell a writes, so it sees the same memory.
      have hag : Agree sys (reads b) (apply sys.L m da) m := by
        rw [hr]
        intro c hc
        subst hs
        rw [get_apply hL]
        have : c ∉ dom da := fun hd => (h _ (l2 sys hE a _ da ha c hd)).1 hc
        rw [lookup_eq_none.mpr this]
        rfl
      rw [l1 sys hL hs b hb s o _ _ hag]
      cases hb' : delta sys b ⟨s, m, o⟩ with
      | error x => rfl
      | ok db =>
        simp only [unionAll_pair]
        rw [d4]
        · rfl
        · intro c hc hc'
          exact (h _ (l2 sys hE a _ da ha c hc')).2 (l2 sys hE b _ db hb' c hc)

/-- **T6.** `seq a b ≈s seq b a` when neither interferes with the other. -/
theorem t6 {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (hE : sys.EntryLoc)
    (a b : Tx) (ha : AllSound sys a) (hb : AllSound sys b) (h₁ : NonInterfering sys a b)
    (h₂ : NonInterfering sys b a) (env : Env S M O) :
    ((∃ d, delta sys (.seq a b) env = .ok d) ↔ (∃ d, delta sys (.seq b a) env = .ok d)) ∧
    ∀ d₁ d₂, delta sys (.seq a b) env = .ok d₁ →
      delta sys (.seq b a) env = .ok d₂ → Equiv d₁ d₂ := by
  rw [t5 sys hL hs hE a b hb h₁, t5 sys hL hs hE b a ha h₂]
  exact t4 sys a b env

/-- **T7.** `when c (all ts) ≡ all (map (when c) ts)` for nonempty `ts`. -/
theorem t7 (c : Reader S M O E Bool Loc) (ts : List Tx) (hne : ts ≠ []) (env : Env S M O) :
    delta sys (.when c (.all ts)) env = delta sys (.all (ts.map (.when c))) env := by
  conv_lhs => rw [delta_when]
  simp only [delta_all]
  cases hc : c.run env with
  | error x =>
    obtain ⟨t, ts', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [deltas_cons, delta_when, hc, bind, Except.bind]
  | ok b =>
    cases b
    · -- Every part is empty.
      have : ∀ us : List Tx, deltas sys (us.map (.when c)) env =
          .ok (List.replicate us.length []) := by
        intro us
        induction us with
        | nil => rfl
        | cons u us ih =>
          simp [deltas_cons, delta_when, hc, ih, bind, Except.bind, List.replicate_succ]
      simp [this, bind, Except.bind, unionAll_empties]
    · have : ∀ us : List Tx, deltas sys (us.map (.when c)) env = deltas sys us env := by
        intro us
        induction us with
        | nil => rfl
        | cons u us ih => simp [deltas_cons, delta_when, hc, ih]
      simp only [this]

/-- **T8.** `when c (seq a b) ≡ seq (when c a) (when c b)` when `a` writes
nothing `c` reads. -/
theorem t8 {L : Lens M Cell V} (hL : LensLaws L) (hs : sys.L = L) (hE : sys.EntryLoc)
    (c : Reader S M O E Bool Loc) (hc : Reader.Sound sys c) (a b : Tx)
    (h : FP.Disjoint (.within (writes sys a)) c.reads) (env : Env S M O) :
    delta sys (.when c (.seq a b)) env = delta sys (.seq (.when c a) (.when c b)) env := by
  obtain ⟨s, m, o⟩ := env
  conv_lhs => rw [delta_when]
  conv_rhs => rw [delta_seq, delta_when]
  cases hcr : c.run ⟨s, m, o⟩ with
  | error x => rfl
  | ok v =>
    cases v
    · simp [bind, Except.bind, apply_nil, delta_when, hcr, d1_override_left]
    · simp only
      rw [delta_seq]
      cases ha : delta sys a ⟨s, m, o⟩ with
      | error x => rfl
      | ok da =>
        simp only [bind, Except.bind]
        -- c reads no cell a writes, so it has the same value after a.
        cases hcf : c.reads with
        | unbounded => rw [hcf] at h; simp [FP.Disjoint] at h
        | within rc =>
          rw [hcf] at h
          have hag : Agree sys c.reads (apply sys.L m da) m := by
            rw [hcf]
            intro c' hc'
            subst hs
            rw [get_apply hL]
            have : c' ∉ dom da := fun hd => h _ (l2 sys hE a _ da ha c' hd) hc'
            rw [lookup_eq_none.mpr this]
            rfl
          rw [delta_when, hc s o _ _ hag, hcr]

end PolicyAlgebra
