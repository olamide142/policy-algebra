# Randomness: four notions kept apart

ADR [0011](adr/0011-explicit-randomness.md) made randomness an explicit input. ADR [0019](adr/0019-stochastic-semantics.md) separates four notions that informal language tends to merge: "random", "independent", "uniform" and "reproducible". Each comes with its own evidence. Labels are as in [stateful-semantics.md](stateful-semantics.md) §0.

## 1. Deterministic pseudorandom streams (what the code computes)

A draw is a pure function:

```text
draw(seed, stream, candidate, bound) =
  key   := splitmix64( splitmix64(seed ⊕ fnv1a(stream)) ⊕ c )
           where c = fnv1a("c:" ^ id) for a candidate, 0 in a context expression
  t     := 2⁶⁴ mod bound
  x_i   := splitmix64(key + i),  i = 0, 1, ...
  draw  := x_j mod bound   for the first j with x_j ≥ t (unsigned)
```

| Claim | Evidence |
|---|---|
| The implementation computes exactly this function | Test R3, against an independent implementation in `test/hardening_tests.ml`; known-answer vectors in `test/random_tests.ml` |
| The result lies in `[0, bound)` and the loop terminates for every `bound ≥ 1` | Proof sketch: `x mod bound < bound`; the loop ends unless `splitmix64(key + i) < t` for every `i`, but `splitmix64` is a bijection on 64-bit words, so its outputs over 2⁶⁴ consecutive counters are every word once, including words `≥ t`. Test RNG1 |

Nothing here is random. "Stream" means a name mixed into the key, nothing more.

## 2. Exact replay (a guarantee)

**Claim.** Evaluating a policy twice with the same snapshot (including seeds), memory and candidates gives the same draws, and therefore the same decision and proposed memory. This assumes deterministic getters (A3).

**Evidence.** Proof: a draw is a function of its arguments (§1), and evaluation is deterministic given deterministic getters. Tests: R3, RNG1, ST1 (replayed simulations), EG1. The bit-level specification is also modelled in Lean (`formal/PolicyAlgebra/Random.lean`) and compared with `Value.uniform` bit for bit by the conformance tests (`uniform` cases, [formal/conformance.md](formal/conformance.md)). That comparison is a test of replay only. It says nothing about uniformity (§3) or independence (§4). **Proof (Lean)** `uniform_range`: the modelled draw lies in `[0, bound)` for a positive 64-bit bound, the contract the expression model assumes.

Replay is the property a runtime, a log or a portable implementation can rely on. It is a property of the function, not of any distribution.

## 3. The ideal uniform model (an idealization)

**Model.** Treat the words `x₀, x₁, …` as independent and uniformly distributed on `[0, 2⁶⁴)`.

**Claim (in the model).** The draw is exactly uniform on `[0, bound)`.

**Evidence.** Proof:
- Accepted words are uniform on `[t, 2⁶⁴)`, an interval of length `2⁶⁴ − t`, which is a multiple of `bound`.
- So `x mod bound` takes each residue equally often.

**Caveat.** The model is false of the code: the words are a deterministic function of the key. The model is the standard idealization under which SplitMix64 is used. Whether the real outputs look uniform is an *empirical* question:
- RNG2 (no modulo bias at `bound = 3·2⁶¹`) and RNG3 (chi-square at a small bound) are statistical tests over fixed seeds.
- They are reproducible regression tests: they cannot flake, and they also cannot prove uniformity.

**Distributional equivalence `≈𝒟`** is defined in the model: two policies are `≈𝒟` if, for every fixed rest of the snapshot, their outputs have the same distribution when the seed is uniform.
- `≡` (equal for every seed) implies `≈𝒟`. Proof: equal functions have equal pushforwards.
- The converse fails (R2): renaming a stream preserves the distribution in the model but changes individual draws.

## 4. Statistical independence (not a theorem)

"Independent" is a property of random variables. It applies only in the ideal model, and even there only for draws with different keys.

| Situation | Status | Evidence |
|---|---|---|
| Same seed, same stream, same candidate | **Identical** draws (perfect dependence), by design: the way to reuse one draw | Proof; Test R5 |
| Same seed, different stream names | Different keys unless `fnv1a(s₁) = fnv1a(s₂)` (a 64-bit hash collision, which exists and can be searched for). Treated as independent **only in the ideal model** | Test RNG4 checks that draws differ, which is not independence |
| Different seeds, different stream names | **Can alias exactly:** `(seed ⊕ h(s₁) ⊕ h(s₂), s₂)` draws what `(seed, s₁)` draws | Proof; Test R4 |
| Two components, one stream name | Rejected by `Compose.check` (`Shared_stream`), a syntactic guard on names | Test R1 |

So `Shared_stream` is a guard against an easy mistake, not a proof of independence. Independence between components relies on Assumption A6: seeds are not chosen adversarially relative to stream names. The draw is not cryptographic. An adversary who controls seeds can correlate components, and one who controls stream names can search for FNV-1a collisions.

## 5. What would strengthen this
- A keyed cryptographic PRF (for example SipHash or BLAKE3) instead of FNV-1a and XOR. It would make aliasing infeasible to find, under a standard computational assumption, rather than easy. This changes every known-answer vector, so it is a versioned format decision for the portable IR, not a patch.
- Exact distributional semantics: the probability that a policy selects `x`, computed by enumerating draws for small bounds in the ideal model. That would let `≈𝒟` be checked rather than only defined.
