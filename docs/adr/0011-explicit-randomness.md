# ADR 0011 — Explicit randomness

Status: accepted (2026-12-30); claims about independence and uniformity refined by [ADR 0019](0019-stochastic-semantics.md)

## Context
README §3.3 and §15.3 require stochastic policies to receive randomness *explicitly* (ξ), so that evaluation stays reproducible: "the distribution is the semantic object, a seeded sample is an execution". The core must contain no implicit randomness (README checklist). Epsilon-greedy, bandits, random sampling and retry jitter need it ([generality.md](../generality.md)).

## Decisions

1. **Randomness is an input, not an effect.** `Expr.uniform ~seed ~stream bound` draws from `[0, bound)`.
   - The seed is a context expression, typically a snapshot feature the caller supplies per evaluation. There is no generator state anywhere.
   - Same seed, same draw: replaying an evaluation or a simulation with the same seeds reproduces it exactly.

2. **A draw is a specified pure function** of the seed, a stream name, the candidate's identity (in a candidate expression) and the bound (`Value.uniform`):
   - it is built from FNV-1a and the SplitMix64 finalizer, with the composition spelled out in `value.mli` so that another implementation (a portable IR, a hardware backend) can reproduce it bit for bit;
   - **streams** give draws for different purposes different keys (exploration vs. arm choice), so adding a draw does not change existing ones; they are independent only in the ideal model and only under the same seed (ADR 0019);
   - **candidate identity** gives per-candidate draws different keys (independent in the ideal model), so `rank [asc (uniform ...)]` is a random order and `filter (uniform ... < p)` is Bernoulli sampling.

3. **No modulo bias.** The draw rejects raw values below `2⁶⁴ mod bound` and retries with the next counter value; every residue is then equally likely. With bound `3·2⁶¹`, a plain modulo would put 3/4 of draws below `2⁶²` instead of the correct 2/3. A test checks the frequency.

4. **Errors and units.** A bound `≤ 0` is `Error.Invalid_bound`. The result has the bound's unit.

5. **Uniform integers only.** Other distributions are built from them: Bernoulli as `uniform < p`, a random permutation as a ranking by draws, weighted choices with arithmetic.

## Consequences
- **Now expressible:** epsilon-greedy as `if_ (uniform[explore](1000) < ε) explore exploit`, and an epsilon-greedy multi-armed bandit with sample-mean estimates. The bandit learns through reward events, as in ADR 0008 (`examples/bandit.ml`). Retry jitter and random sampling are one expression each.
- **Laws:** known-answer vectors for SplitMix64 and FNV-1a, range and determinism (RNG1), no modulo bias (RNG2), near-uniformity (RNG3), stream and candidate independence (RNG4), and epsilon-greedy properties (EG1–EG4). The statistical checks use fixed seeds, so they are reproducible regression tests, not flaky ones.

## Not decided
- **Cryptographic strength:** none is claimed. This is for simulation and policy exploration, not security.
- **Reasoning about distributions:** for example, computing a policy's exact action probabilities. That needs a semantics over distributions; today only sampled executions exist.
