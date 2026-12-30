# ADR 0006 — Stateful policies (track R3, first slice)

Status: accepted (2026-12-30)

## Context
[generality.md](../generality.md) shows that state across evaluations is the largest gap: 12 of 29 benchmark policies need it. README §3.3 gives the target form

```text
P(s_t, x_t, m_t; θ) = (y_t, m'_t, d_t)
```

with `m` *policy-local* memory, distinct from the authoritative domain state, and `m'` a *proposed* update. README §15.2 asks for counters, history, transitions, explicit time and a deterministic reference simulation across epochs. Every v0.1 guarantee must survive: purity, determinism, no hidden clock, inspectable structure and typed errors.

## Decisions

1. **A stateful policy is a stateless policy plus a symbolic transition.**
   - **Decide:** an ordinary `Policy.t` evaluated over an environment `Env.t = { snapshot; memory; outcome }`. Memory is read through declared features, exactly like snapshot data, so every existing primitive, law, check and rewrite applies to the decision unchanged.
   - **Observe:** a library-provided summarizer (`Outcome.of_selection`, `of_allocation`, `of_verdict`, `of_set`) that turns the decision into an `Outcome`: the selected candidates, and whether the decision was accepted.
   - **Transition:** a small symbolic language that computes the next memory from the previous memory, the snapshot and the outcome.

2. **Memory is the adapter's own type; the core touches it only through declared cells.** A `Memory.register` is a named `int64` cell (with a unit, a getter and a setter). A `Memory.table` is a named map from candidate ID to `int64`. The library never inspects the memory value otherwise. This mirrors how features keep domain types out of the core, and needs no unsafe casts.

3. **Transitions are symbolic and simultaneous.**
   - **Constructors:** `set register e` (a context expression), `set_each table e` (a candidate expression, written for each selected candidate), `when_ c t` (a context condition), `all [t1; ...]`.
   - **Simultaneous:** every right-hand side is evaluated against the *pre-step* memory and the outcome. All writes are then applied. Order inside `all` therefore does not matter.
   - **Conflicts are errors:** writing one cell twice in one step is `Conflicting_write`. Exclusive `when_` branches may target the same cell, because only writes that actually happen count.

4. **Phases are separated.** Outcome features (`Outcome.selected_count`, `Outcome.accepted`) exist only after the decision. `Stateful.check` rejects a decision policy that reads them (`Outcome_read_in_decision`), and evaluating one before the outcome exists is `Missing_feature`.

5. **Time is data.** There is no clock. "Now" is a snapshot feature, and refills or timeouts are computed with arithmetic on ticks.

6. **The core proposes; the caller commits.** `Stateful.step` returns `(decision, proposed memory)`. Whether to keep the new memory is the caller's decision, because a runtime may discard it when the decision is not committed. `Simulate.run` is a deterministic reference simulator that commits every step and records the history.

7. **No multiplication in this slice.** A token bucket's refill (`elapsed * rate`) mixes units ("tick" times "token per tick"), which name-only units cannot express. The rate limiter instead uses the **generic cell rate algorithm (GCRA)**, an equivalent formulation of the token bucket in which every quantity is a time in ticks. Multiplication stays deferred (it is still needed for PID, autoscaling and backoff).

## First targets
- **Round robin**, as least-recently-served: memory table `last_served`; decide `rank [asc last_served; asc seq] >>> take 1`; transition `set_each last_served now`. A never-served candidate reads an explicit default declared with the table feature.
- **Rate limiting (GCRA)**, with one register `tat`, the theoretical arrival time:
  - parameters: interval `T` (ticks per request), burst `B`, tolerance `τ = (B − 1)·T`, all fixed literals;
  - decide: `if_ (tat <= now + τ) (rank [asc seq] >>> take 1 >>> accept) (reject "rate limited")`;
  - transition: `when_ accepted (set tat (max_ tat now + T))`.

  Guarantee: for accepted requests at times `aᵢ` (in order), `aⱼ − aᵢ ≥ (j − i − (B − 1))·T` for every `i < j`. That is, at most `B + L/T` acceptances in any window of length `L`.

## Deferred
- **LRU/LFU history driven by access events.** These need transitions over a set other than the decision's selection.
- **Retry with exponential backoff:** needs powers or shifts.
- **Delayed feedback** as a first-class event stream.
- **Stochastic policies:** explicit seeded randomness is track R5.
- **Memory schema versioning and migration**, for the adaptive runtime.

## Consequences
The stateless algebra is unchanged; state is a layer on top. Laws about state (replay determinism, order-independence of `all`, phase separation, and the round-robin and token-bucket invariants) are tested as properties.
