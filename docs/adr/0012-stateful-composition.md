# ADR 0012 — Formal semantics of stateful composition

Status: accepted (2026-12-30)

## Context
State (ADR 0006), events (ADR 0008), numeric decisions (ADR 0009) and randomness (ADR 0011) were each specified on their own. What it means to *compose* stateful policies was undefined. Does a second component see the first's memory updates? How are conflicting updates detected? How do failures and rejections propagate? How do events interact with decisions? When are two randomized policies equivalent? These answers determine what a compiler may reorder and what a runtime must guarantee. The owner prioritized this foundation over further benchmark coverage.

## Decisions

1. **Memory updates have a delta semantics.** A transition denotes a delta: a finite map from cells to values, computed without changing memory. Committing it is a separate step (`⊕`).
   - Memory accessors must be lawful lenses: an adapter contract, like getter purity.
   - The full definitions, laws and proofs are in [stateful-semantics.md](../stateful-semantics.md).

2. **Two compositions, at both levels.**
   - **Simultaneous:** `all` for transitions, `Compose.par` for policies. Parts read the same memory; deltas are combined by disjoint union, and a shared cell is a conflict error.
   - **Sequential:** `Transition.seq` and `Compose.seq`. The second part reads the first's writes, and its own writes override.
   - Neither is the default: the author chooses.

3. **Static read and write sets.** `Transition.reads` / `writes`, `Stateful.reads` / `writes` and `Compose.non_interfering` state the conditions under which the two compositions agree (T5, P3) or commute (T6, P6).

4. **Failure is atomic; rejection is data.**
   - Any error in a composite step is the result, and no memory is proposed.
   - A rejection is a successful decision. The transition decides what it means for memory, and `when accepted` gives "no change" (P5).

5. **Equivalence of randomized policies is per seed** (`≡`). Distributional equivalence (`≈𝒟`) is weaker, and is defined but not mechanized. `Compose.check` rejects a random stream shared by two components, whose draws would otherwise be identical.

6. **The pure algebra stays a subset.** `Stateful.of_pure` embeds a pure policy, using `Policy.map_snapshot`, with no memory reads or writes. All pure laws continue to apply to decisions.

## Consequences
- **New code:**
  - `Transition.seq`, deltas (`delta`, `union`, `override`, `commit`), and read/write/stream analysis;
  - the `Compose` module;
  - `Stateful.of_pure`, `step_delta` and `react_delta`;
  - `Policy.map_snapshot`, `Expr.map_snapshot`, `Inspect.streams` and `Error.Shared_stream`.
- **Behavior change:** a conflict inside a nested `all` is now reported when the inner `all` is evaluated, so the first error may differ from the flattened form (T3 is `≈s`).
- **Tests:** laws T1–T8 and P1–P6 are checked on random transitions over three registers and two tables, including conflicts (about 28% of generated pairs) and evaluation errors (about 9%). Counterexamples C9–C11, randomness tests R1–R2, and injected bugs confirm the tests can fail.
