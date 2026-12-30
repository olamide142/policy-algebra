# ADR 0008 — Event-driven transitions

Status: accepted (2026-12-30)

## Context
In ADR 0006, memory changes only after a decision. Some policies decide rarely but must remember often. An LRU or LFU cache decides only *evictions*, while its history (last access, access count) changes on every *access*. [generality.md](../generality.md) listed this gap for LRU and LFU.

## Decisions

1. **A stateful policy has a second transition, `on_event`**, set with `Stateful.on_event t p`; it defaults to `unchanged`. It uses the same symbolic language as the decision transition.

2. **Events are candidate sets.** `Stateful.react c ~memory s events` applies `on_event` with the event's candidates as the outcome's selection, marked accepted. So `set_each` writes once per involved candidate, and `Env.was_selected` means "involved in this event". No decision is evaluated.

3. **Same semantics and checks as a decision's transition.**
   - Semantics: simultaneous writes, conflicting writes are errors, and a failed step writes nothing.
   - Checks: `Stateful.check` validates `on_event` like `transition`, and feature conflicts are checked across all three parts.

4. **The mechanism stays outside.** Deciding *when* an event happens, such as cache membership and capacity, is the caller's job. `examples/cache.ml` contains such a driver.

## Deferred
- **One event kind per policy.** Several kinds (access, insertion, expiry) would need a named family of event transitions.
- **Event payloads beyond the candidates involved** (for example, a measured latency). Today they must be snapshot features of the event step.
- **Delayed feedback** that refers back to an earlier decision by identity.

## Consequences
- **Now expressible:** LRU (`rank [asc last_access] >>> take 1`, with `on_event: last_access := now`) and LFU with LRU tie-breaking. LFU's count is reset on eviction, using the decision transition.
- **Laws:** CA1 and CA2 compare both caches with direct reference implementations.
