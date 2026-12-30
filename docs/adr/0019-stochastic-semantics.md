# ADR 0019 — Stochastic semantics: four notions

Status: accepted (2026-12-30)

## Context
ADR 0011 spoke of "independent" streams and "uniform" draws. Those are statements about random variables, while the code computes a deterministic function. Some claims were stronger than the evidence, for example that different streams are independent.

## Decision
The project distinguishes, in documentation and in tests ([randomness.md](../randomness.md)):
1. **Deterministic pseudorandom streams.** The bit-level function. It is a specification, tested against an independent implementation (R3).
2. **Exact replay.** A guarantee: same inputs give the same draws. Proof, plus tests.
3. **The ideal uniform model.** In it, a draw is exactly uniform (proof). Whether the real outputs look uniform is empirical: statistical regression tests with fixed seeds, no proof.
4. **Statistical independence.** Meaningful only in the ideal model, for different keys. It is **not** guaranteed:
   - one stream drawn twice is identical (R5);
   - different seeds can alias different streams exactly (R4);
   - FNV-1a collisions exist.

## Consequences
- `Shared_stream` is documented as a syntactic guard, not an independence proof.
- Assumption A6 (seeds not adversarial) is recorded in the assumption ledger.
- RNG4's wording ("independent") now means "different" in the test description; independence is not claimed.
- Not changed: the draw function itself. Replacing FNV-1a with a keyed PRF would change every known-answer vector, so it belongs with the portable IR's versioned format.
