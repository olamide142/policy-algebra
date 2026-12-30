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
- `Ctx c` → `eval_ctx(s, c)`; `Ctx_int n` → `n`; `Ctx_field f` → `get f s`, or `Missing_feature(f, none)`.
- `Cmp(op, l, r)` → evaluate `l`, then `r`, then compare with `Int64.compare`.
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

## Observable output
The decision value: the ordered IDs of a candidate set, ranking or selection; for an allocation, the ordered selected IDs plus `used` and `remaining`. Traces and error messages are diagnostics and are not part of the equivalence used by law tests.

## Not guaranteed
Optimality of greedy packing; dimensional correctness beyond declared-unit equality; purity of adapter getters (assumed); any property of a proposal once it leaves the evaluator (freshness, commit).
