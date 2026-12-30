# ADR 0010 — Aggregates and aggregate guards

Status: accepted (2026-12-30)

## Context
`compute` (ADR 0009) outputs a number from the snapshot alone. Some decisions need a number *about the candidates*: how many were selected, their total cost, or the worst latency among them. Quorum selection needs a guard on such a number: accept only if at least `k` replicas were chosen. Without it, `take k` silently returns fewer, the same "quietly degrade" pitfall as README §8.3.

## Decisions

1. **A members witness says what an aggregate ranges over.** `('a, 'c) members` is a GADT: `Of_set`, `Of_ranked`, `Of_selection`, `Of_allocation` (the packed candidates). It fixes the input type `'a` and gives the checker the candidate type `'c`, so an aggregate over the wrong collection does not compile (`compile_fail/count_wrong_members.ml`).

2. **Four aggregates:**
   - `Count` (unitless);
   - `Sum e` (checked; overflow names the candidate whose term overflowed);
   - `Min_or (e, d)` and `Max_or (e, d)`, which return the context expression `d` for an empty collection.

   The empty case is explicit: the library does not invent an identity element.

3. **Two policy constructors.**
   - `Aggregate (m, agg)` outputs the number, like `compute`.
   - `Require (m, agg, op, k)` is an aggregate guard. It passes its input unchanged as `Accepted` iff `agg op k` holds, and otherwise rejects it with the printed requirement as the reason.

4. **Evaluation and checking.** An aggregate evaluates its expression for each member in collection order, stopping at the first error. `Check` requires `d` and `k` to have the aggregate's unit.

## Consequences
- **Quorum selection is now fully expressible:** `filter available >>> rank [asc latency] >>> take k >>> require Of_selection Count Ge k` (`examples/quorum.ml`, law QU1).
- **Laws:** AG1 (references, errors included), AG2 (`filter` then `count`) and AG3 (`require` after `take`).

## Deferred
Aggregates inside expressions (for example, ranking by a candidate's share of a sum) would require a two-pass evaluation order, which the expression language does not have.
