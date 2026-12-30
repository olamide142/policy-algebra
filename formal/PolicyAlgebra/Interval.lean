import PolicyAlgebra.Rational

/-!
# M3 · The interval domain

Model of `lib/interval.ml`. Specification: `docs/analysis.md` §3 (I1–I7).
Endpoints are mathematical integers, as `Wide` endpoints are exact.
-/

namespace PolicyAlgebra

/-- `Interval.t`: `Bot`, or `[lo, hi]`. -/
inductive Ival
  | bot
  | I (lo hi : ℤ)
  deriving DecidableEq, Repr

namespace Ival

/-- `γ`, for integers. -/
def mem (x : ℤ) : Ival → Prop
  | bot => False
  | I lo hi => lo ≤ x ∧ x ≤ hi

/-- `γ`, for rationals (a rational's value hull). -/
def memQ (q : ℚ) : Ival → Prop
  | bot => False
  | I lo hi => (lo : ℚ) ≤ q ∧ q ≤ hi

instance (x : ℤ) (t : Ival) : Decidable (mem x t) := by cases t <;> unfold mem <;> infer_instance

theorem memQ_intCast {x : ℤ} {t : Ival} : memQ (x : ℚ) t ↔ mem x t := by
  cases t <;> simp [memQ, mem]

def ofWide (lo hi : ℤ) : Ival := if lo ≤ hi then I lo hi else bot
def point (n : ℤ) : Ival := I n n
def int64 : Ival := I minI maxI

def join : Ival → Ival → Ival
  | bot, x => x
  | x, bot => x
  | I a b, I c d => I (min a c) (max b d)

def meet : Ival → Ival → Ival
  | bot, _ => bot
  | _, bot => bot
  | I a b, I c d => ofWide (max a c) (min b d)

def subset : Ival → Ival → Prop
  | bot, _ => True
  | I _ _, bot => False
  | I a b, I c d => c ≤ a ∧ b ≤ d

instance (a b : Ival) : Decidable (subset a b) := by
  cases a <;> cases b <;> unfold subset <;> infer_instance

def withinInt64 (t : Ival) : Prop := subset t int64
def outsideInt64 (t : Ival) : Prop := t ≠ bot ∧ meet t int64 = bot
instance (t : Ival) : Decidable (withinInt64 t) := by unfold withinInt64; infer_instance
instance (t : Ival) : Decidable (outsideInt64 t) := by unfold outsideInt64; infer_instance

def clip (t : Ival) : Ival := meet t int64
def containsZero (t : Ival) : Prop := mem 0 t
instance (t : Ival) : Decidable (containsZero t) := by unfold containsZero; infer_instance
def isPointZero (t : Ival) : Prop := t = I 0 0
instance (t : Ival) : Decidable (isPointZero t) := by unfold isPointZero; infer_instance

def lower : Ival → Option ℤ
  | bot => none
  | I lo _ => some lo

def upper : Ival → Option ℤ
  | bot => none
  | I _ hi => some hi

/-- `Interval.far`, the stand-in for ±∞ in half-lines. -/
def far : ℤ := maxI * maxI
def atMost (x : ℤ) : Ival := ofWide (-far) x
def atLeast (x : ℤ) : Ival := ofWide x far

def add : Ival → Ival → Ival
  | I a b, I c d => I (a + c) (b + d)
  | _, _ => bot

def sub : Ival → Ival → Ival
  | I a b, I c d => I (a - d) (b - c)
  | _, _ => bot

/-- The hull of four points (`Interval.hull` of a four-element list). -/
def hull4 (p q r s : ℤ) : Ival := I (min (min p q) (min r s)) (max (max p q) (max r s))

def mul : Ival → Ival → Ival
  | I a b, I c d => hull4 (a * c) (a * d) (b * c) (b * d)
  | _, _ => bot

def min_ : Ival → Ival → Ival
  | I a b, I c d => I (min a c) (min b d)
  | _, _ => bot

def max_ : Ival → Ival → Ival
  | I a b, I c d => I (max a c) (max b d)
  | _, _ => bot

def corners (r : Rounding) (a b c d : ℤ) : Ival :=
  hull4 (divRound r a c) (divRound r a d) (divRound r b c) (divRound r b d)

/-- `Interval.div`: split the divisor at zero, take the corners of each part. -/
def div (r : Rounding) (x y : Ival) : Ival :=
  match x with
  | bot => bot
  | I a b =>
    [meet y (atMost (-1)), meet y (atLeast 1)].foldl
      (fun acc part => match part with
        | bot => acc
        | I c d => join acc (corners r a b c d)) bot

def magnitude : Ival → Option ℤ
  | bot => none
  | I a b => some (max |a| |b|)

/-- Signed width of an integer (`Wide.signed_width`). -/
def sw (x : ℤ) : ℕ :=
  if 0 ≤ x then Nat.size x.toNat + 1 else Nat.size (-x - 1).toNat + 1

/-- `Interval.signed_width`. -/
def width : Ival → Option ℕ
  | bot => none
  | I a b => some (max (sw a) (sw b))

/-! ## Membership lemmas (I1–I7) -/

theorem mem_ofWide {x lo hi : ℤ} (h1 : lo ≤ x) (h2 : x ≤ hi) : mem x (ofWide lo hi) := by
  unfold ofWide; rw [ite_eq_left (h1.trans h2)]; exact ⟨h1, h2⟩

theorem memQ_ofWide {q : ℚ} {lo hi : ℤ} (h1 : (lo : ℚ) ≤ q) (h2 : q ≤ hi) :
    memQ q (ofWide lo hi) := by
  unfold ofWide
  have : lo ≤ hi := by exact_mod_cast h1.trans h2
  rw [ite_eq_left this]; exact ⟨h1, h2⟩

/-- **I1.** -/
theorem mem_join_left {x : ℤ} {a : Ival} (b : Ival) (h : mem x a) : mem x (join a b) := by
  cases a <;> cases b <;> simp_all [join, mem]

theorem mem_join_right {x : ℤ} (a : Ival) {b : Ival} (h : mem x b) : mem x (join a b) := by
  cases a <;> cases b <;> simp_all [join, mem]

theorem memQ_join_left {q : ℚ} {a : Ival} (b : Ival) (h : memQ q a) : memQ q (join a b) := by
  cases a <;> cases b <;> simp_all [join, memQ]

theorem memQ_join_right {q : ℚ} (a : Ival) {b : Ival} (h : memQ q b) : memQ q (join a b) := by
  cases a <;> cases b <;> simp_all [join, memQ]

/-- **I1.** -/
theorem mem_meet {x : ℤ} {a b : Ival} (ha : mem x a) (hb : mem x b) : mem x (meet a b) := by
  cases a <;> cases b <;> simp_all [meet, mem]
  exact mem_ofWide (max_le ha.1 hb.1) (le_min ha.2 hb.2)

theorem memQ_meet {q : ℚ} {a b : Ival} (ha : memQ q a) (hb : memQ q b) : memQ q (meet a b) := by
  cases a <;> cases b <;> simp_all [meet, memQ]
  apply memQ_ofWide
  · push_cast; exact max_le ha.1 hb.1
  · push_cast; exact le_min ha.2 hb.2

theorem mem_of_meet {x : ℤ} {a b : Ival} (h : mem x (meet a b)) : mem x a ∧ mem x b := by
  cases a <;> cases b <;> simp_all [meet, mem, ofWide]
  split_ifs at h with h'
  · simp only [max_le_iff, le_min_iff] at h; omega
  · simp at h

theorem meet_ne_bot_of_mem {x : ℤ} {a b : Ival} (ha : mem x a) (hb : mem x b) : meet a b ≠ bot := by
  intro h; have := mem_meet ha hb; rw [h] at this; exact this

/-- **I6.** -/
theorem mem_clip {x : ℤ} {t : Ival} (h : mem x t) (hx : Fits x) : mem x (clip t) :=
  mem_meet h hx

theorem memQ_clip {q : ℚ} {t : Ival} (h : memQ q t) (hq : FitsQ q) : memQ q (clip t) := by
  apply memQ_meet h
  obtain ⟨a, b⟩ := fitsQ_bounds hq
  exact ⟨a, b⟩

theorem not_mem_bot (x : ℤ) : ¬ mem x bot := id

theorem fits_of_mem_int64 {x : ℤ} (h : mem x int64) : Fits x := h

theorem mem_int64 {x : ℤ} (h : Fits x) : mem x int64 := h

theorem mem_point (n : ℤ) : mem n (point n) := ⟨le_rfl, le_rfl⟩

theorem mem_subset {x : ℤ} {a b : Ival} (h : mem x a) (hs : subset a b) : mem x b := by
  cases a <;> cases b <;> simp_all [subset, mem]; omega

/-- An interval within `int64` only holds 64-bit values. -/
theorem fits_of_within {x : ℤ} {t : Ival} (h : mem x t) (hw : withinInt64 t) : Fits x :=
  mem_subset h hw

/-- An interval disjoint from `int64` holds no 64-bit value. -/
theorem not_fits_of_outside {x : ℤ} {t : Ival} (h : mem x t) (ho : outsideInt64 t) : ¬ Fits x := by
  intro hx; exact meet_ne_bot_of_mem h (mem_int64 hx) ho.2

theorem eq_zero_of_isPointZero {x : ℤ} {t : Ival} (h : mem x t) (hz : isPointZero t) : x = 0 := by
  rw [isPointZero] at hz; subst hz; simp [mem] at h; omega

/-- **I2.** -/
theorem mem_add {x y : ℤ} {a b : Ival} (ha : mem x a) (hb : mem y b) : mem (x + y) (add a b) := by
  cases a <;> cases b <;> simp_all [add, mem]; omega

theorem mem_sub {x y : ℤ} {a b : Ival} (ha : mem x a) (hb : mem y b) : mem (x - y) (sub a b) := by
  cases a <;> cases b <;> simp_all [sub, mem]; omega

theorem memQ_add {x y : ℚ} {a b : Ival} (ha : memQ x a) (hb : memQ y b) : memQ (x + y) (add a b) := by
  cases a <;> cases b <;> simp_all [add, memQ]; constructor <;> linarith

theorem memQ_sub {x y : ℚ} {a b : Ival} (ha : memQ x a) (hb : memQ y b) : memQ (x - y) (sub a b) := by
  cases a <;> cases b <;> simp_all [sub, memQ]; constructor <;> linarith

/-- A product on a box lies between its corner products (over `ℚ`). -/
theorem mul_between {a b c d x y : ℚ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  -- x·y lies between a·y and b·y; a·y between a·c and a·d; b·y between b·c and b·d.
  have hlo : min (a * y) (b * y) ≤ x * y := by
    rcases le_total 0 y with hy | hy
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hy)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hy)
  have hhi : x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy | hy
    · exact (mul_le_mul_of_nonneg_right hx2 hy).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx1 hy).trans (le_max_left _ _)
  have ha : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 h),
        (mul_le_mul_of_nonneg_left hy2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 h),
        (mul_le_mul_of_nonpos_left hy1 h).trans (le_max_left _ _)⟩
  have hb : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 h),
        (mul_le_mul_of_nonneg_left hy2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 h),
        (mul_le_mul_of_nonpos_left hy1 h).trans (le_max_left _ _)⟩
  constructor
  · refine le_trans ?_ hlo
    rw [le_min_iff]
    exact ⟨(min_le_left _ _).trans ha.1, (min_le_right _ _).trans hb.1⟩
  · refine hhi.trans ?_
    rw [max_le_iff]
    exact ⟨ha.2.trans (le_max_left _ _), hb.2.trans (le_max_right _ _)⟩

/-- **I3.** -/
theorem memQ_mul {x y : ℚ} {a b : Ival} (ha : memQ x a) (hb : memQ y b) :
    memQ (x * y) (mul a b) := by
  cases a <;> cases b <;> simp_all only [mul, memQ, hull4]
  obtain ⟨h1, h2⟩ := mul_between ha.1 ha.2 hb.1 hb.2
  constructor
  · push_cast; exact h1
  · push_cast; exact h2

theorem mem_mul {x y : ℤ} {a b : Ival} (ha : mem x a) (hb : mem y b) : mem (x * y) (mul a b) := by
  rw [← memQ_intCast] at ha hb ⊢
  push_cast
  exact memQ_mul ha hb

/-- **I4.** -/
theorem mem_min {x y : ℤ} {a b : Ival} (ha : mem x a) (hb : mem y b) : mem (min x y) (min_ a b) := by
  cases a <;> cases b <;> simp_all [min_, mem]

theorem mem_max {x y : ℤ} {a b : Ival} (ha : mem x a) (hb : mem y b) : mem (max x y) (max_ a b) := by
  cases a <;> cases b <;> simp_all [max_, mem]; omega

theorem memQ_min {x y : ℚ} {a b : Ival} (ha : memQ x a) (hb : memQ y b) :
    memQ (min x y) (min_ a b) := by
  cases a <;> cases b <;> simp_all only [min_, memQ]
  push_cast
  constructor
  · exact min_le_min ha.1 hb.1
  · exact min_le_min ha.2 hb.2

theorem memQ_max {x y : ℚ} {a b : Ival} (ha : memQ x a) (hb : memQ y b) :
    memQ (max x y) (max_ a b) := by
  cases a <;> cases b <;> simp_all only [max_, memQ]
  push_cast
  constructor
  · exact max_le_max ha.1 hb.1
  · exact max_le_max ha.2 hb.2

/-- A quotient on a box whose divisor has one sign lies between its corner
quotients. -/
theorem div_between {a b c d x y : ℚ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d)
    (hs : 0 < c ∨ d < 0) :
    min (min (a / c) (a / d)) (min (b / c) (b / d)) ≤ x / y ∧
      x / y ≤ max (max (a / c) (a / d)) (max (b / c) (b / d)) := by
  have hinv : 1 / d ≤ 1 / y ∧ 1 / y ≤ 1 / c := by
    rcases hs with h | h
    · exact ⟨one_div_le_one_div_of_le (by linarith) hy2, one_div_le_one_div_of_le h hy1⟩
    · exact ⟨(one_div_le_one_div_of_neg h (by linarith)).mpr hy2,
        (one_div_le_one_div_of_neg (by linarith) (by linarith)).mpr hy1⟩
  obtain ⟨h1, h2⟩ := mul_between hx1 hx2 hinv.1 hinv.2
  simp only [mul_one_div] at h1 h2
  constructor
  · refine le_trans (le_of_eq ?_) h1
    rw [min_comm (a / d) (a / c), min_comm (b / d) (b / c)]
  · refine h2.trans (le_of_eq ?_)
    rw [max_comm (a / d) (a / c), max_comm (b / d) (b / c)]

theorem round_min (r : Rounding) (p q : ℚ) : roundQ r (min p q) = min (roundQ r p) (roundQ r q) := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, min_eq_left (roundQ_mono r h)]
  · rw [min_eq_right h, min_eq_right (roundQ_mono r h)]

theorem round_max (r : Rounding) (p q : ℚ) : roundQ r (max p q) = max (roundQ r p) (roundQ r q) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, max_eq_right (roundQ_mono r h)]
  · rw [max_eq_left h, max_eq_left (roundQ_mono r h)]

/-- The rounded quotient of a point of the box lies in the corners' hull. -/
theorem mem_cornersQ (r : Rounding) {a b c d : ℤ} {x y : ℚ} (hx1 : (a : ℚ) ≤ x) (hx2 : x ≤ b)
    (hy1 : (c : ℚ) ≤ y) (hy2 : y ≤ d) (hs : 0 < c ∨ d < 0) :
    mem (roundQ r (x / y)) (corners r a b c d) := by
  have hs' : (0 : ℚ) < c ∨ (d : ℚ) < 0 := by
    rcases hs with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  obtain ⟨h1, h2⟩ := div_between hx1 hx2 hy1 hy2 hs'
  have l := roundQ_mono r h1
  have u := roundQ_mono r h2
  simp only [round_min, round_max] at l u
  exact ⟨l, u⟩

/-- Every 64-bit value lies within `±far`. -/
theorem far_bounds {x : ℤ} (h : Fits x) : -far ≤ x ∧ x ≤ far := by
  rw [fits_iff] at h; simp only [far, maxI]; constructor <;> nlinarith [h.1, h.2]

theorem one_le_far : (1 : ℤ) ≤ far := by norm_num [far, maxI]

theorem atLeast_one : atLeast 1 = I 1 far := by
  simp [atLeast, ofWide, one_le_far]

theorem atMost_neg_one : atMost (-1) = I (-far) (-1) := by
  have := one_le_far
  simp only [atMost, ofWide]; rw [ite_eq_left (by omega)]

/-- A divisor at least 1 lies in the positive part. -/
theorem part_pos {yv : Ival} {y : ℚ} (hy : memQ y yv) (h1 : 1 ≤ y) (h2 : y ≤ far) :
    ∃ c d, meet yv (atLeast 1) = I c d ∧ 0 < c ∧ (c : ℚ) ≤ y ∧ y ≤ d := by
  cases yv with
  | bot => exact hy.elim
  | I e f =>
    obtain ⟨he, hf⟩ := hy
    have hle : max e 1 ≤ min f far := by
      have : ((max e 1 : ℤ) : ℚ) ≤ ((min f far : ℤ) : ℚ) := by
        push_cast; exact (max_le he h1).trans (le_min hf h2)
      exact_mod_cast this
    refine ⟨max e 1, min f far, ?_, by omega, ?_, ?_⟩
    · simp [meet, atLeast_one, ofWide, hle]
    · push_cast; exact max_le he h1
    · push_cast; exact le_min hf h2

/-- A divisor at most -1 lies in the negative part. -/
theorem part_neg {yv : Ival} {y : ℚ} (hy : memQ y yv) (h1 : y ≤ -1) (h2 : -far ≤ y) :
    ∃ c d, meet yv (atMost (-1)) = I c d ∧ d < 0 ∧ (c : ℚ) ≤ y ∧ y ≤ d := by
  cases yv with
  | bot => exact hy.elim
  | I e f =>
    obtain ⟨he, hf⟩ := hy
    have hle : max e (-far) ≤ min f (-1) := by
      have : ((max e (-far) : ℤ) : ℚ) ≤ ((min f (-1) : ℤ) : ℚ) := by
        push_cast; exact (max_le he h2).trans (le_min hf h1)
      exact_mod_cast this
    refine ⟨max e (-far), min f (-1), ?_, by omega, ?_, ?_⟩
    · simp [meet, atMost_neg_one, ofWide, hle]
    · push_cast; exact max_le he h2
    · push_cast; exact le_min hf h1

/-- **I5** (over `ℚ`). For a divisor of magnitude at least 1 (and within
`±far`), the rounded quotient lies in `div r x y`. -/
theorem mem_divQ (r : Rounding) {x y : ℚ} {a b : ℤ} {yv : Ival} (hx1 : (a : ℚ) ≤ x)
    (hx2 : x ≤ b) (hy : memQ y yv) (hy1 : 1 ≤ |y|) (hyf : |y| ≤ far) :
    mem (roundQ r (x / y)) (div r (I a b) yv) := by
  simp only [div, List.foldl_cons, List.foldl_nil]
  rcases le_or_gt 0 y with hpos | hneg
  · rw [abs_of_nonneg hpos] at hy1 hyf
    obtain ⟨c, d, hp, hc, h1, h2⟩ := part_pos hy hy1 hyf
    rw [hp]
    exact mem_join_right _ (mem_cornersQ r hx1 hx2 h1 h2 (Or.inl hc))
  · rw [abs_of_neg hneg] at hy1 hyf
    obtain ⟨c, d, hp, hd, h1, h2⟩ := part_neg hy (by linarith) (by linarith)
    rw [hp]
    have hm := mem_join_right bot (mem_cornersQ r hx1 hx2 h1 h2 (Or.inr hd))
    cases meet yv (atLeast 1) with
    | bot => exact hm
    | I _ _ => exact mem_join_left _ hm

/-- **I5.** For a nonzero 64-bit divisor in `y`, the rounded quotient lies in
`div r x y`. -/
theorem mem_div (r : Rounding) {x y : ℤ} {a b : Ival} (ha : mem x a) (hb : mem y b)
    (hy : y ≠ 0) (hyf : Fits y) : mem (divRound r x y) (div r a b) := by
  cases a with
  | bot => exact ha.elim
  | I lo hi =>
    obtain ⟨f1, f2⟩ := far_bounds hyf
    have h1 : (1 : ℚ) ≤ |(y : ℚ)| := by
      have : (1 : ℤ) ≤ |y| := Int.one_le_abs hy
      exact_mod_cast this
    have h2 : |(y : ℚ)| ≤ far := by
      have : |y| ≤ far := abs_le.mpr ⟨f1, f2⟩
      exact_mod_cast this
    exact mem_divQ r (by exact_mod_cast ha.1) (by exact_mod_cast ha.2) (memQ_intCast.mpr hb) h1 h2

/-! ## I7: widths -/

/-- `x` fits in `w` bits of two's complement. -/
def SFits (w : ℕ) (x : ℤ) : Prop := -(2 : ℤ) ^ (w - 1) ≤ x ∧ x < 2 ^ (w - 1)

theorem sfits_mono {w w' : ℕ} {x : ℤ} (hw : w ≤ w') (h : SFits w x) : SFits w' x := by
  have : (2 : ℤ) ^ (w - 1) ≤ 2 ^ (w' - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem sfits_sw (x : ℤ) : SFits (sw x) x := by
  unfold sw SFits
  split_ifs with h
  · simp only [Nat.add_sub_cancel]
    have := Nat.lt_size_self x.toNat
    constructor
    · have : (0 : ℤ) ≤ 2 ^ Nat.size x.toNat := by positivity
      linarith
    · have e : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h
      rw [← e]; exact_mod_cast this
  · simp only [Nat.add_sub_cancel]
    have := Nat.lt_size_self (-x - 1).toNat
    have e : ((-x - 1).toNat : ℤ) = -x - 1 := Int.toNat_of_nonneg (by omega)
    have : (-x - 1 : ℤ) < 2 ^ Nat.size (-x - 1).toNat := by rw [← e]; exact_mod_cast this
    constructor
    · linarith
    · have : (0 : ℤ) < 2 ^ Nat.size (-x - 1).toNat := by positivity
      linarith

/-- **I7.** Every member of an interval fits in its width. -/
theorem sfits_width {x lo hi : ℤ} (h : mem x (I lo hi)) : SFits (max (sw lo) (sw hi)) x := by
  obtain ⟨h1, h2⟩ := h
  rcases le_total 0 x with hx | hx
  · apply sfits_mono (le_max_right _ _)
    have hh : 0 ≤ hi := hx.trans h2
    have := sfits_sw hi
    unfold sw at this ⊢
    rw [ite_eq_left hh] at this ⊢
    simp only [SFits, Nat.add_sub_cancel] at this ⊢
    exact ⟨by have : (0 : ℤ) ≤ 2 ^ Nat.size hi.toNat := by positivity
              linarith, by linarith [this.2]⟩
  · apply sfits_mono (le_max_left _ _)
    rcases lt_or_eq_of_le hx with hx' | hx'
    · have hl : lo < 0 := lt_of_le_of_lt h1 hx'
      have := sfits_sw lo
      unfold sw at this ⊢
      rw [ite_eq_right (by omega)] at this ⊢
      simp only [SFits, Nat.add_sub_cancel] at this ⊢
      exact ⟨by linarith [this.1], by
        have : (0 : ℤ) < 2 ^ Nat.size (-lo - 1).toNat := by positivity
        linarith⟩
    · subst hx'
      have := sfits_sw lo
      unfold SFits at this ⊢
      constructor
      · have : (0 : ℤ) ≤ 2 ^ (sw lo - 1) := by positivity
        linarith
      · positivity

theorem sfits_width_of_mem {x : ℤ} {t : Ival} (h : mem x t) :
    ∃ w, t.width = some w ∧ SFits w x := by
  cases t with
  | bot => exact h.elim
  | I lo hi => exact ⟨_, rfl, sfits_width h⟩

end Ival

end PolicyAlgebra
