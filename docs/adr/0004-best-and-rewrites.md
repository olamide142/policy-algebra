# ADR 0004 — `Best` primitive and the scope of rewrites

Status: accepted (2026-12-30)

## Context
README §6.4 and §8.2 name `Rank(keys) >> Take(1) ≡ Best(keys)` as a law and an optimization. Phase 4 asks for lawful transformations as small documented functions, not a general optimizing compiler.

## Decisions
- Add `Policy.Best : key list → (candidate set → selection)`, evaluated by a single linear scan (`Ranked.best`). It shares the ranking comparator with `Rank` and evaluates keys in the same order, so `rank ks >>> take 1 ≡ best ks`, including the first error (law R1). Named policies keep the reference form `rank >>> take 1`; `best` is a rewrite target.
- `lib/rewrite.ml` provides five independent functions, one per law, plus `simplify`, a fixed sequence of them. There is no search, cost model or fixpoint engine.
- Every rewrite states the equivalence it preserves: exact (`≡`), decision + success (`≈s`) or decision only (`≈d`). Filter fusion preserves only `≈s`, because it changes which error is reported first. This is documented, not hidden.

## Evidence
`bench/bench.exe` (one machine, indicative): at n = 10⁶, over two runs, `rank >>> take 1` took 1.1–1.4 s and `best` 40–44 ms, with identical decisions and identical feature reads (2·n).
