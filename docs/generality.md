# Generality benchmark: status after Phase 5g

The research question in README §1 and §15 is whether a small set of primitives can express a substantial range of decision policies. This file records, for each benchmark policy in README §15.4–15.7, whether the current algebra expresses it, which constructors it uses, and what is missing. Update it when the vocabulary changes.

**Status key**
- **E**: the policy is fully expressible: as a stateless policy over adapter-supplied features, or (marked "stateful") as a stateful policy whose memory updates are symbolic transitions ([ADR 0006](adr/0006-stateful-policies.md)).
- **D**: the *decision step* is expressible, but the policy also needs state, timers or a mechanism outside the algebra (for example maintaining access history).
- **N**: not expressible; the missing capability is named.

Vocabulary as of this file: `filter`, `rank` (lexicographic, with ID tie-break), `take`/`best`, `greedy_pack`, `if_`, `both`/`fst_`/`snd_`, `guard`/`accept`/`reject`, `compute` (numeric decisions), `aggregate`/`require` (count, sum, min, max; aggregate guards); expressions with comparisons, logic, seeded uniform draws (`uniform`) and checked `add`/`sub`/`mul`/`div_floor`/`div_ceil`/`min`/`max` over a unit algebra; snapshot-scoped context expressions. State: memory registers and tables, read as features; transitions `set`, `set_each`, `when_`, `all`, driven by the decision's outcome or by events (`on_event`).

## Resource management (§15.4)

| Policy | Status | Expressed as / missing |
|---|---|---|
| FIFO | E | `rank [asc seq] >>> take 1` |
| Round robin | E (stateful) | least recently served: `rank [asc last_served; asc seq] >>> take 1`; transition `last_served[selected] := now` (`examples/round_robin.ml`, law ST3) |
| SJF | E | `rank [asc duration; asc seq] >>> take 1` |
| LRU | E (stateful) | decide `rank [asc last_access] >>> take 1`; on access event `last_access := now` (`examples/cache.ml`, law CA1) |
| LFU | E (stateful) | decide `rank [asc count; asc last_access] >>> take 1`, reset the evicted entry's count; on access event `count := count + 1; last_access := now` (law CA2) |
| Best fit | E | `filter (capacity >= demand) >>> rank [asc (capacity - demand)] >>> take 1` (`Named.best_fit`) |
| Fair share | E (stateful) | Dominant resource fairness by progressive filling: `filter fits >>> rank [asc_rat (max (cpu_used / cpu_cap) (mem_used / mem_cap))] >>> first`, with exact rational shares (ADR 0022) and per-user usage tables updated by the transition (`examples/drf.ml`, laws DRF1, DRF2). Weighted max-min fairness is the same pattern with weights dividing the shares. |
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
| Replica placement | N | whether one replica fits one node is expressible with `pack` over CPU, memory and so on (`examples/node_admission.ml`). Missing: assigning replicas to many nodes (an assignment output, not a selection) and topology constraints (anti-affinity, spreading). |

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
| Epsilon-greedy | E (stateful) | `if_ (uniform[explore](1000) < ε) (rank [asc uniform[arm]] >>> take 1) (rank [desc estimate] >>> take 1)`, with seeded explicit randomness (`examples/bandit.ml`, laws EG1–EG3) |
| Multi-armed bandits | E (stateful) | epsilon-greedy over sample-mean estimates `⌊total·1000 / max(pulls, 1)⌋`, learning through reward events (law EG4). UCB and Thompson sampling need square roots or sampling from posteriors. |
| Reinforcement learning | N | state, reward, policy optimization |
| Bayesian decision policy | N | belief updates, expected utility |
| Robust control | N | optimization under uncertainty |

## Summary

| | E | D | N | Total |
|---|---:|---:|---:|---:|
| Resource management | 10 | 1 | 1 | 12 |
| Networking and reliability | 2 | 3 | 3 | 8 |
| Authorization | 0 | 1 | 1 | 2 |
| Learning and control | 3 | 0 | 4 | 7 |
| **All** | **15** | **5** | **9** | **29** |

20 of 29 benchmark policies have an expressible decision step, using 18 policy constructors, one expression language and four transition constructors. Constructors added for specific benchmark families: `If` (admission gates), `Compute` (numeric decisions such as PID) and `Require` (quorum). Best fit needed only checked subtraction. The state layer added no policy constructors: stateful decisions are ordinary policies over an environment that includes memory.

**What is missing, by how many benchmark policies need it** (a policy can need several):

| Missing capability | Policies |
|---|---:|
| Estimation or learning beyond sample means | 3 (congestion control, reinforcement learning, Bayesian) |
| Multi-bin allocation (placement: an assignment output, not a selection); vector feasibility (ADR 0014) and fair share (ADR 0022) are now expressible | 2 |
| Optimization (constrained, sequential or under uncertainty) | 2 (model predictive control, robust control) |
| Four-valued decisions and combining operators | 2 |
| History windows (aggregates over past steps) | 1 (autoscaling stabilization) |
| Graph traversal | 1 |
| Partial orders (non-transitive preference) | 1 |

**After Phase 5g.** Event-driven transitions closed LRU and LFU, numeric decisions closed PID, aggregate guards closed quorum selection, and explicit randomness closed epsilon-greedy and the bandit. No single gap dominates any more. The largest are estimation (4) and randomness (3), and both need design decisions: what a seeded random source means for determinism and replay (README R5), and how statistical state is represented. No small, well-scoped extension remains: every remaining gap needs a design decision. The remaining gaps are estimation beyond sample means, multi-resource allocation, optimization, four-valued authorization and graph traversal. The counts are rough: the benchmark rows are coarse, and "D" understates how much of a real system lives outside the decision step.

**After Phase 7a.** Exact rationals and `mul_div` (ADR 0022) closed fair share. Dominant resource fairness is a stateful policy ranking users by exact dominant share. Rounded shares were not enough: they tie users whose shares differ (C17). The remaining gaps all need design decisions, as before: estimation, optimization, four-valued authorization, placement as assignment, and graph traversal.
