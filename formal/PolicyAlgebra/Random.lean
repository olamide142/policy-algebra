import PolicyAlgebra.Arith

/-!
# M4 · The deterministic random draw, bit for bit

Model of `Value.fnv1a`, `Value.splitmix64` and `Value.uniform`
(`lib/value.mli`, ADR 0011), on `UInt64`, whose arithmetic is modulo
`2^64` like OCaml's `Int64`. Seeds are converted by two's complement
(`UInt64.ofInt`), which is how OCaml's `Int64` bits read as unsigned.

The expression model (`Expr.lean`) keeps the draw abstract
(`Valuation.draw`, with only its range contract `DrawOK`). This module gives
the concrete function so the conformance harness can compare draws with
OCaml bit for bit (`docs/formal/conformance.md`), and proves that it meets
the contract (`uniform_range`), so it is a valid instance of `draw`.

**Replay versus statistics.** What is checked here is replay: the same
inputs give the same output as OCaml. That the output is uniform (no modulo
bias, by rejecting `x < 2^64 mod bound`) is an argument about the
distribution of SplitMix64's output; it is documented, not proved, and the
conformance tests do not test it.

**Fuel.** OCaml's rejection loop has no bound. Each try is rejected with
probability `(2^64 mod bound) / 2^64 < 1/2`, so the model stops after 128
tries and returns `none`; for that to differ from OCaml, 128 consecutive
SplitMix64 outputs would have to fall below `2^64 mod bound`.
-/

namespace PolicyAlgebra

/-- 64-bit FNV-1a of a string's UTF-8 bytes. -/
def fnv1a (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The SplitMix64 output for state `z`. -/
def splitmix64 (z : UInt64) : UInt64 :=
  let z := z + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Draws `i, i+1, …` until one is at least `t`, then reduce it. -/
def drawLoop (key t b : UInt64) : ℕ → UInt64 → Option UInt64
  | 0, _ => none
  | fuel + 1, i =>
    let x := splitmix64 (key + i)
    if t ≤ x then some (x % b) else drawLoop key t b fuel (i + 1)

/-- `Value.uniform ~seed ~stream ~candidate ~bound`. -/
def uniform (seed : ℤ) (stream : String) (cand : Option String) (bound : ℤ) : Option ℤ :=
  if bound ≤ 0 then none
  else
    let b : UInt64 := UInt64.ofNat bound.toNat
    let c : UInt64 := match cand with
      | none => 0
      | some id => fnv1a ("c:" ++ id)
    let key := splitmix64 (splitmix64 (UInt64.ofInt seed ^^^ fnv1a stream) ^^^ c)
    let t := (0 - b) % b
    (drawLoop key t b 128 0).map fun x => (x.toNat : ℤ)

theorem drawLoop_mod {key t b : UInt64} :
    ∀ {fuel : ℕ} {i y : UInt64}, drawLoop key t b fuel i = some y → ∃ x, y = x % b
  | 0, _, _, h => by simp [drawLoop] at h
  | fuel + 1, i, y, h => by
    simp only [drawLoop] at h
    split_ifs at h
    · cases h; exact ⟨_, rfl⟩
    · exact drawLoop_mod h

/-- **The draw meets its contract** (`Valuation.DrawOK`): a 64-bit positive
bound gives a result in `[0, bound)`. -/
theorem uniform_range {seed : ℤ} {stream : String} {cand : Option String} {bound x : ℤ}
    (hb : bound ≤ maxI) (h : uniform seed stream cand bound = some x) : 0 ≤ x ∧ x < bound := by
  unfold uniform at h
  split_ifs at h with hpos
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨z, rfl⟩ := drawLoop_mod hy
  have hlt : bound.toNat < 2 ^ 64 := by
    have : bound < 2 ^ 64 := lt_of_le_of_lt hb (by unfold maxI; norm_num)
    omega
  have hbn : (UInt64.ofNat bound.toNat).toNat = bound.toNat := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt
  refine ⟨Int.natCast_nonneg _, ?_⟩
  rw [UInt64.toNat_mod, hbn]
  have : z.toNat % bound.toNat < bound.toNat := Nat.mod_lt _ (by omega)
  omega

end PolicyAlgebra
