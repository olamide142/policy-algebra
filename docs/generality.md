# Generality benchmark: status after Phase 5f

The research question in README §1 and §15 is whether a small set of primitives can express a substantial range of decision policies. This file records, for each benchmark policy in README §15.4–15.7, whether the current algebra expresses it, which constructors it uses, and what is missing. Update it when the vocabulary changes.

**Status key**
- **E**: the policy is fully expressible: as a stateless policy over adapter-supplied features, or (marked "stateful") as a stateful policy whose memory updates are symbolic transitions ([ADR 0006](adr/0006-stateful-policies.md)).
- **D**: the *decision step* is expressible, but the policy also needs state, timers or a mechanism outside the algebra (for example maintaining access history).
- **N**: not expressible; the missing capability is named.

Vocabulary as of this file: `filter`, `rank` (lexicographic, with ID tie-break), `take`/`best`, `greedy_pack`, `if_`, `both`/`fst_`/`snd_`, `guard`/`accept`/`reject`, `compute` (numeric decisions), `aggregate`/`require` (count, sum, min, max; aggregate guards); expressions with comparisons, logic and checked `add`/`sub`/`mul`/`div_floor`/`div_ceil`/`min`/`max` over a unit algebra; snapshot-scoped context expressions. State: memory registers and tables, read as features; transitions `set`, `set_each`, `when_`, `all`, driven by the decision's outcome or by events (`on_event`).

## Resource management (§15.4)

| Policy | Status | Expressed as / missing |
|---|---|---|
| FIFO | E | `rank [asc seq] >>> take 1` |
| Round robin | E (stateful) | least recently served: `rank [asc last_served; asc seq] >>> take 1`; transition `last_served[selected] := now` (`examples/round_robin.ml`, law ST3) |
| SJF | E | `rank [asc duration; asc seq] >>> take 1` |
| LRU | E (stateful) | decide `rank [asc last_access] >>> take 1`; on access event `last_access := now` (`examples/cache.ml`, law CA1) |
| LFU | E (stateful) | decide `rank [asc count; asc last_access] >>> take 1`, reset the evicted entry's count; on access event `count := count + 1; last_access := now` (law CA2) |
| Best fit | E | `filter (capacity >= demand) >>> rank [asc (capacity - demand)] >>> take 1` (`Named.best_fit`) |
| Fair share | N | max-min or weighted fairness: iterative, multi-resource allocation |
| Rate limiting | E (stateful) | GCRA: `if_ (tat <= now + τ) (... >>> accept) (reject "rate limited")`; transition `when accepted: tat := max(tat, now) + T` (`examples/rate_limiter.ml`, laws ST4, ST5). Also as a token bucket with unit-checked refill `(now − last) × rate`, in tick × token/tick (`examples/token_bucket.ml`, laws TB1, TB2). |
| Load balancing | E | `rank [asc load] >>> take 1` |
| Consistent hashing (rendezvous) | E | `rank [desc hash] >>> take 1`, with `hash(key, node)` an adapter-declared deterministic feature |
| Autoscaling | D | the HPA rule `clamp(⌈current·metric / target⌉)` as `rank [asc shortfall; asc replicas] >>> take 1` over candidate replica counts (`examples/autoscaler.ml`, law AS1). Missing: the stabilization window (history of recommendations) and switching cost. |
| Power management | N | performance and energy optimization |

## Networking and reliability (§15.5)

| Policy | Status | Expressed as / missing |
|---|---|---|
| Shortest-path routing | N | graph traversal |
| BGP route selection | D | the eligibility and lexicographic steps (`filter >>> rank [desc local_pref; asc path_len; ...] >>> take 1`). BGP's MED rule compares routes only from the same neighbouring AS, so the real preference is not a total order; it is not expressible as a lexicographic ranking. |
| Congestion control | N | feedback state, estimation |
| Traffic shaping | D | the conformance test is the GCRA limiter; *delaying* non-conforming packets until they conform is a queueing mechanism outside the algebra |
| Failover | D | `filter healthy >>> rank [desc priority] >>> take 1`; failure detection is a mechanism |
| Retry with backoff | E (stateful) | gate on `now >= next_at` and an attempt limit; transition `next_at := now + delay; delay := min(cap, delay × 2)`, reset on reported success (`examples/retry_backoff.ml`, law RB1). Jitter needs randomness. |
| Quorum selection | E | `filter available >>> rank [asc latency] >>> take k >>> require Of_selection Count Ge k` (`examples/quorum.ml`, law QU1) |
| Replica placement | N | multi-resource and topology constraints |

## Authorization (§15.6)

| Policy | Status | Expressed as / missing |
|---|---|---|
| Single rule (RBAC role or ABAC attribute check) | D | a predicate with `guard`/`accept`/`reject`. `Verdict` is two-valued; Permit / Deny / Not_applicable / Indeterminate is missing. |
| Combining rules (deny-overrides, permit-overrides, first-applicable) | N | four-valued decisions and combining operators |

## Learning and control (§15.7)

| Policy | Status | Missing |
|---|---|---|
| PID | E (stateful) | `compute(clamp(⌊(kp·e + ki·∫e + ⌊kd·Δe / dt⌋) / 1000⌋))` with fixed-point gains in derived units; transition `integral := clamp(integral + e·dt); prev := e` (`examples/pid.ml`, laws PID1, PID2) |
| Model predictive control | N | constrained sequential optimization |
| Epsilon-greedy | N | explicit randomness |
| Multi-armed bandits | N | state, randomness, estimation |
| Reinforcement learning | N | state, reward, policy optimization |
| Bayesian decision policy | N | belief updates, expected utility |
| Robust control | N | optimization under uncertainty |

## Summary

| | E | D | N | Total |
|---|---:|---:|---:|---:|
| Resource management | 9 | 1 | 2 | 12 |
| Networking and reliability | 2 | 3 | 3 | 8 |
| Authorization | 0 | 1 | 1 | 2 |
| Learning and control | 1 | 0 | 6 | 7 |
| **All** | **12** | **5** | **12** | **29** |

17 of 29 benchmark policies have an expressible decision step, using 17 policy constructors, one expression language and four transition constructors. Constructors added for specific benchmark families: `If` (admission gates), `Compute` (numeric decisions such as PID) and `Require` (quorum). Best fit needed only checked subtraction. The state layer added no policy constructors: stateful decisions are ordinary policies over an environment that includes memory.

**What is missing, by how many benchmark policies need it** (a policy can need several):

| Missing capability | Policies |
|---|---:|
| Estimation or learning (state plus statistics) | 4 (congestion control, bandits, reinforcement learning, Bayesian) |
| Explicit randomness | 3 (epsilon-greedy, bandits, reinforcement learning; also retry jitter) |
| Multi-resource or iterative allocation | 3 |
| Optimization (constrained, sequential or under uncertainty) | 2 (model predictive control, robust control) |
| Four-valued decisions and combining operators | 2 |
| History windows (aggregates over past steps) | 1 (autoscaling stabilization) |
| Graph traversal | 1 |
| Partial orders (non-transitive preference) | 1 |

**After Phase 5f.** Event-driven transitions closed LRU and LFU, numeric decisions closed PID, and aggregate guards closed quorum selection. No single gap dominates any more. The largest are estimation (4) and randomness (3), and both need design decisions: what a seeded random source means for determinism and replay (README R5), and how statistical state is represented. No small, well-scoped extension remains: every remaining gap needs a design decision. The counts are rough: the benchmark rows are coarse, and "D" understates how much of a real system lives outside the decision step.
