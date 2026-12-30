# Generality benchmark: status after Phase 5a

The research question in README §1 and §15 is whether a small set of primitives can express a substantial range of decision policies. This file records, for each benchmark policy in README §15.4–15.7, whether the current algebra expresses it, which constructors it uses, and what is missing. Update it when the vocabulary changes.

**Status key**
- **E**: the policy's decision is fully expressible as a stateless policy over adapter-supplied features.
- **D**: the *decision step* is expressible, but the policy also needs state, timers or a mechanism outside the algebra (for example maintaining access history).
- **N**: not expressible; the missing capability is named.

Vocabulary as of this file: `filter`, `rank` (lexicographic, with ID tie-break), `take`/`best`, `greedy_pack`, `if_`, `both`/`fst_`/`snd_`, `guard`/`accept`/`reject`; expressions with comparisons, logic and checked `add`/`sub`/`min`/`max`; snapshot-scoped context expressions.

## Resource management (§15.4)

| Policy | Status | Expressed as / missing |
|---|---|---|
| FIFO | E | `rank [asc seq] >>> take 1` |
| Round robin | N | persistent cursor (state) and modular arithmetic |
| SJF | E | `rank [asc duration; asc seq] >>> take 1` |
| LRU (victim choice) | D | `rank [asc last_access] >>> take 1`; maintaining access history needs state |
| LFU (victim choice) | D | `rank [asc access_count] >>> take 1`; counters need state |
| Best fit | E | `filter (capacity >= demand) >>> rank [asc (capacity - demand)] >>> take 1` (`Named.best_fit`) |
| Fair share | N | max-min or weighted fairness: iterative, multi-resource allocation |
| Rate limiting | D | `if_ (tokens >= 1) (... >>> accept) (reject "rate")`; token refill and consumption need state and a clock |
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
| Traffic shaping | D | admission gate via `if_`/`reject`; token-bucket state needed |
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
| Resource management | 5 | 3 | 4 | 12 |
| Networking and reliability | 0 | 4 | 4 | 8 |
| Authorization | 0 | 1 | 1 | 2 |
| Learning and control | 0 | 0 | 7 | 7 |
| **All** | **5** | **8** | **16** | **29** |

13 of 29 benchmark policies have an expressible decision step, using 14 policy constructors and one expression language. Only one constructor was added specifically for a benchmark family (`If`, for admission gates); best fit needed only checked subtraction.

**What is missing, by how many benchmark policies need it** (a policy can need several):

| Missing capability | Policies |
|---|---:|
| State across evaluations (counters, history, cursors) | 12 |
| Multiplication, division or fixed-point arithmetic | 4 |
| Explicit randomness | 3 |
| Multi-resource or iterative allocation | 3 |
| Four-valued decisions and combining operators | 2 |
| Graph traversal | 1 |
| Aggregate (set-level) guards | 1 |
| Partial orders (non-transitive preference) | 1 |

This is the evidence for the next research track. **State (README R3) is by far the largest gap.** Arithmetic beyond add, subtract, min and max comes next. The counts are rough: the benchmark rows are coarse, and "D" understates how much of a real system lives outside the decision step.
