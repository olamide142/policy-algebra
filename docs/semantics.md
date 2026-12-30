# Reference semantics (v0.1)

This is the executable specification the interpreter in `lib/eval.ml` implements. Design rationale is in `docs/adr/`.

## Valid input domain
- A snapshot `s` of any type, treated as immutable.
- A candidate set: a finite sequence of candidates with distinct string IDs, in a given order.
- Feature getters that are pure functions of `(s, candidate)` or `s`, returning `int64` or `bool`, or `None` for missing.
- A policy that has passed `Check.policy`.

## Expressions
`eval(s, x, e)`:
- `Int n` → `n`; `Bool b` → `b`.
- `Field f` → `get f s x`, or `Missing_feature(f, id x)` if absent.
- `Snapshot f` → `get f s`, or `Missing_feature(f, none)`.
- `Ctx e` → evaluate the context expression `e` against `s` alone. A context expression is an expression whose candidate type is the abstract `scope`, so it can read only snapshot features and literals. Its errors report no candidate.
- `Uniform{seed; stream; bound}` → evaluate the context expression `seed`, then `bound`. If `bound ≤ 0`, the result is `Invalid_bound`; otherwise it is `Value.uniform ~seed ~stream ~candidate ~bound`, where `candidate` is the current candidate's ID, or none in a context expression. That is a fixed function specified in `value.mli`, uniform on `[0, bound)`.
- `Arith(op, l, r)` → evaluate `l`, then `r`, then:
  - `Add`, `Sub`, `Mul`: the exact result, or `Overflow` if it is outside signed 64-bit range;
  - `Div_floor`: `⌊l / r⌋`; `Div_ceil`: `⌈l / r⌉`. If `r = 0`, `Division_by_zero`; `min_int / −1` is `Overflow`;
  - `Min`, `Max`: cannot fail.
- `Cmp(op, l, r)` → evaluate `l`, then `r`, then compare with `Int64.compare`.
- `Mul_div(ρ, a, b, c)` → evaluate `a`, `b`, `c`; `Division_by_zero` if `c = 0`; otherwise `ρ(a·b / c)` computed exactly, or `Overflow` if it does not fit ([exact-arithmetic.md](exact-arithmetic.md)).
- Rationals (ADR 0022): `Of_int e` → `e/1`; `Rat_arith(op, l, r)` → evaluate `l`, then `r`, then the exact result in lowest terms, `Division_by_zero` for a zero divisor, `Overflow` if the reduced result does not fit; `Rat_cmp` → the exact order, cannot fail; `Round(ρ, q)` → `ρ(q)`, cannot fail.
- `And(l, r)` → `l`; if false, `false` without evaluating `r`; else `r`. `Or` dually. `Not`.

## Decision primitives
- **Filter(p)**: the subsequence of `X` for which `p` is true, in input order. The first predicate error aborts.
- **Rank(k1..kn)**: for each candidate in order, evaluate `k1..kn` once. Sort by the keys lexicographically (`Asc`: smaller first; `Desc`: larger first; using comparison only), then ID ascending. The output contains every input candidate exactly once. `n = 0` gives ID order.
- **Take(k)**, `k >= 0`: the first `min(k, |R|)` ranked candidates. `k < 0` is rejected by `Check`.
- **Best(k1..kn)**: the first element of `Rank(k1..kn)`, as a selection of size 0 or 1, computed by one linear scan. Keys are evaluated exactly as by Rank, so the first error is the same.
- **Greedy_pack(c, B)**: evaluate `B` once; `B < 0` → `Negative_budget`. Scan `R` in order with `remaining := B`: evaluate `c(x)`; if `c(x) < 0` → `Negative_cost`; if `c(x) <= remaining`, select `x` and subtract; otherwise record `Skipped(c(x), remaining)` and continue. Result: selected (subsequence of `R`), `used = B - remaining`, `remaining`, and one decision per candidate.
  Invariants: `0 <= used <= B`, `used + remaining = B`, the sum of selected costs is `used`, and the selected IDs are distinct.

## Composition
- `Id` returns its input. `Then(P, Q)` evaluates `P`, then `Q` on its result; an error in `P` is the result.
- **If(c, P, Q)**: evaluate the context predicate `c` once; if that fails, that is the result. Otherwise evaluate only `P` (if `c` is true) or only `Q`.
- **Both(P, Q)**: evaluate `P`, then `Q`, on the same input; the result is the pair. An error in `P` means `Q` is not evaluated. **Fst** / **Snd** project a pair.
- `partition p` is `Both(Filter p, Filter (not p))` (derived).

## Verdicts
- **Guard(p)** on a selection `S`: evaluate `p` for each candidate of `S`, in order, stopping at the first error. If every result is true, `Accepted S`; otherwise `Rejected { reason = "guard(p)"; violations }`, where the violations are the candidates with `false`, in order. `S` is never changed.
- **Accept** wraps its input as `Accepted`. **Reject(r)** ignores its input and returns `Rejected { reason = r; violations = [] }`.
- A rejection is a successful evaluation. Errors are reserved for invalid input.

## Numeric decisions
**Compute(e)**: evaluate the context expression `e` against the snapshot, ignoring the input. The result is the `int64` value, with `e`'s unit; an error in `e` is the result. In a stateful policy, `Outcome.of_number` passes the value to the transition, which reads it with `Env.output`.

## Aggregates
Let `M` be the members of the input: every candidate of a set or ranking, the selected candidates of a selection, or the packed candidates of an allocation, in order.
- **Count** → `|M|`.
- **Sum e** → evaluate `e` on each member in order, adding with overflow checking; the first error stops evaluation.
- **Min_or(e, d)** / **Max_or(e, d)** → if `M` is empty, evaluate `d`; otherwise the least or greatest value of `e` over `M`, stopping at the first error.
- **Aggregate(m, agg)** returns the aggregate.
- **Require(m, agg, op, k)** evaluates the aggregate, then `k`. If `agg op k`, it returns `Accepted input`; otherwise `Rejected { reason = "require(agg op k)"; violations = [] }`.

## Proposals
`Proposal.make ~version P s x` evaluates the context expression `version` against `s`, then `P` (traced). It records the version, `P`'s printed form and read set, the decision and the trace. `Proposal.validate ~current_version` fails with `Stale_snapshot` unless the versions are equal.

## Stateful policies
The formal semantics of memory updates and of composing stateful policies (deltas, `seq` and `par`, laws and counterexamples) is in [stateful-semantics.md](stateful-semantics.md). This section summarizes one policy's step.

A stateful policy is `(decide, observe, transition)`. One step, from snapshot `s`, candidates `X` and memory `m`:
1. evaluate `decide` over `Env.before s m`, giving the decision `y` (an error stops the step);
2. compute `o = observe y`; the summarizers give the selected candidates in decision order, and `accepted` (false only for a rejected verdict);
3. evaluate `transition` over `Env.after (Env.before s m) o`, giving `m'` (an error stops the step);
4. return `(y, m')`. Nothing is committed.

**Reads.** Memory features read `m`, the memory before the step. A table entry missing for a candidate reads the table feature's declared default, or is `Missing_feature` if it has none. Outcome features are missing during step 1.

**Transitions.**
- `set r e`: evaluate the context expression `e`; write it to register `r`.
- `set_each t e`: for each selected candidate `x`, in order, evaluate `e` at `x`; write it to `t[x]`.
- `when_ c t`: evaluate the context condition `c`; if true, `t`, else nothing.
- `all [t₁; …; tₙ]`: each `tᵢ` in order.

Every right-hand side is evaluated against the same environment (pre-step memory and outcome), and the first error stops the step. Then, if any cell is written more than once, the step fails with `Conflicting_write` (the first repeated cell, in evaluation order). Otherwise all writes are applied. The result does not depend on the order of `all`'s elements.

**Events.** `react ~memory s E` applies the `on_event` transition (default `unchanged`) to `Env.after (Env.before s m) o`, where `o` selects the candidates of `E` in order and is accepted. It uses the same transition semantics and errors as above. No decision is evaluated.

**Simulation.** `simulate ~init [(s₁, X₁); …]` runs the steps in order, each from the previous step's `m'`. It returns every `(yᵢ, mᵢ)`, or the index and error of the first failing step.

**Check.** `Stateful.check` reports the decision's `Check` errors, transition unit and expression errors (a right-hand side's unit must equal its cell's; a literal adopts it), feature conflicts across decision and transition, and `Outcome_read_in_decision`.

## Observable output
The decision value: the ordered IDs of a candidate set, ranking or selection; for an allocation, the ordered selected IDs plus `used` and `remaining`. Traces and error messages are diagnostics and are not part of the equivalence used by law tests.

## Units
A unit is a product of named base units with integer exponents (`Value.Measure`). Two units are equal iff their canonical forms are equal. `Check` enforces:
- comparison, `add`, `sub`, `min_` and `max_` operands have equal units, and the result has that unit; a literal adopts its partner's unit;
- `mul` multiplies its operands' units, and the divisions divide them; a literal counts as dimensionless here.

There is no unit conversion and no instant/duration distinction.

## Not guaranteed
Optimality of greedy packing; dimensional correctness beyond the unit algebra (no conversion, no affine time); purity of adapter getters (assumed); any property of a proposal once it leaves the evaluator (freshness, commit).
