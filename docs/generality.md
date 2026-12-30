# Generality benchmark: status after Phase 5b

The research question in README §1 and §15 is whether a small set of primitives can express a substantial range of decision policies. This file records, for each benchmark policy in README §15.4–15.7, whether the current algebra expresses it, which constructors it uses, and what is missing. Update it when the vocabulary changes.

**Status key**
- **E**: the policy is fully expressible: as a stateless policy over adapter-supplied features, or (marked "stateful") as a stateful policy whose memory updates are symbolic transitions ([ADR 0006](adr/0006-stateful-policies.md)).
- **D**: the *decision step* is expressible, but the policy also needs state, timers or a mechanism outside the algebra (for example maintaining access history).
- **N**: not expressible; the missing capability is named.

Vocabulary as of this file: `filter`, `rank` (lexicographic, with ID tie-break), `take`/`best`, `greedy_pack`, `if_`, `both`/`fst_`/`snd_`, `guard`/`accept`/`reject`; expressions with comparisons, logic and checked `add`/`sub`/`min`/`max`; snapshot-scoped context expressions. State: memory registers and tables, read as features; transitions `set`, `set_each`, `when_`, `all`, driven by the decision's outcome.

## Resource management (§15.4)

| Policy | Status | Expressed as / missing |
|---|---|---|
| FIFO | E | `rank [asc seq] >>> take 1` |
| Round robin | E (stateful) | least recently served: `rank [asc last_served; asc seq] >>> take 1`; transition `last_served[selected] := now` (`examples/round_robin.ml`, law ST3) |
| SJF | E | `rank [asc duration; asc seq] >>> take 1` |
| LRU (victim choice) | D | `rank [asc last_access] >>> take 1`. History is updated by *accesses*, not by the eviction decision; transitions driven by other events are missing. |
| LFU (victim choice) | D | `rank [asc access_count] >>> take 1`; counters are updated by accesses, as for LRU |
| Best fit | E | `filter (capacity >= demand) >>> rank [asc (capacity - demand)] >>> take 1` (`Named.best_fit`) |
| Fair share | N | max-min or weighted fairness: iterative, multi-resource allocation |
| Rate limiting | E (stateful) | GCRA: `if_ (tat <= now + τ) (... >>> accept) (reject "rate limited")`; transition `when accepted: tat := max(tat, now) + T` (`examples/rate_limiter.ml`, laws ST4, ST5). Equivalent to a token bucket with all quantities in ticks. |
| Load balancing | E | `rank [asc load] >>> take 1` |
| Consistent hashing (rendezvous) | E | `rank [desc hash] >>> take 1`, with `hash(key, node)` an adapter-declared deterministic feature |
| Autoscaling | N | feedback state; multiplication or division; switching cost |
| Power management | N | performance and energy optimization |

## Networking and reliability (§15.5)

| Policy | Status | Expressed as / missing |
|---|---|---|
| Shortest-path routing | N | graph traversal |
| BGP route selection | D | the eligibility and lexicographic steps (`filter >>> rank [desc local_pref; asc path_len; ...] >>> take 1`). BGP's MED rule compares routes only from the same neighbouring AS, so the real preference is not a total order; it is not expressible as a lexicographic ranking. |
| Congestion control | N | feedback state, estimation |
| Traffic shaping | D | the conformance test is the GCRA limiter; *delaying* non-conforming packets until they conform is a queueing mechanism outside the algebra |
| Failover | D | `filter healthy >>> rank [desc priority] >>> take 1`; failure detection is a mechanism |
| Retry with backoff | N | state, timers, multiplication (exponential backoff) |
| Quorum selection | D | `filter available >>> rank ... >>> take k`; "at least k selected" needs an aggregate guard |
| Replica placement | N | multi-resource and topology constraints |

## Authorization (§15.6)

| Policy | Status | Expressed as / missing |
|---|---|---|
| Single rule (RBAC role or ABAC attribute check) | D | a predicate with `guard`/`accept`/`reject`. `Verdict` is two-valued; Permit / Deny / Not_applicable / Indeterminate is missing. |
| Combining rules (deny-overrides, permit-overrides, first-applicable) | N | four-valued decisions and combining operators |

## Learning and control (§15.7)

| Policy | Status | Missing |
|---|---|---|
| PID | N | state (integral, previous error); multiplication or fixed-point |
| Model predictive control | N | constrained sequential optimization |
| Epsilon-greedy | N | explicit randomness |
| Multi-armed bandits | N | state, randomness, estimation |
| Reinforcement learning | N | state, reward, policy optimization |
| Bayesian decision policy | N | belief updates, expected utility |
| Robust control | N | optimization under uncertainty |

## Summary

| | E | D | N | Total |
|---|---:|---:|---:|---:|
| Resource management | 7 | 2 | 3 | 12 |
| Networking and reliability | 0 | 4 | 4 | 8 |
| Authorization | 0 | 1 | 1 | 2 |
| Learning and control | 0 | 0 | 7 | 7 |
| **All** | **7** | **7** | **15** | **29** |

14 of 29 benchmark policies have an expressible decision step, using 14 policy constructors, one expression language and four transition constructors. Only one constructor was added specifically for a benchmark family (`If`, for admission gates); best fit needed only checked subtraction. The state layer added no policy constructors: stateful decisions are ordinary policies over an environment that includes memory.

**What is missing, by how many benchmark policies need it** (a policy can need several):

| Missing capability | Policies |
|---|---:|
| Multiplication, division or fixed-point arithmetic | 4 (autoscaling, retry with backoff, PID, congestion control) |
| Explicit randomness | 3 |
| Multi-resource or iterative allocation | 3 |
| Estimation or learning (state plus statistics) | 4 (congestion control, bandits, reinforcement learning, Bayesian) |
| Transitions driven by events other than the decision | 2 (LRU, LFU) |
| Four-valued decisions and combining operators | 2 |
| Graph traversal | 1 |
| Aggregate (set-level) guards | 1 |
| Partial orders (non-transitive preference) | 1 |

**After Phase 5b.** State across evaluations is no longer the blocking gap by itself: every benchmark policy that still needs state also needs something else, most often multiplication (4) or estimation (4). **The next track is arithmetic (multiplication and division with a unit discipline that can express rates)**, which unblocks retry with backoff and, together with the existing state layer, PID and autoscaling. Event-driven transitions (LRU, LFU) are a small extension of the state layer. The counts are rough: the benchmark rows are coarse, and "D" understates how much of a real system lives outside the decision step.
