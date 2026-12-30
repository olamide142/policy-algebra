# Extension guide

## Add a domain (no core changes)
1. Define your candidate and snapshot record types.
2. Declare one `Feature.candidate` per observation and one `Feature.snapshot` per context quantity, each with a namespace, name, value type and unit (`Value.Measure`). A getter returns `None` when a value is missing. Getters must be pure.
3. Build a `Candidate_set` with `Candidate_set.of_list ~id`.
4. Compose policies from `Policy` and `Expr`, then run them with `Eval.check_and_run`, or `Check.policy` followed by `Eval.run` / `Eval.run_traced`.

See `examples/inference_requests.ml` and `examples/work_allocation.ml`. They share `examples/acceptance.ml` unchanged.

## Add a named policy (no core changes)
Write a function that composes existing primitives, as in `lib/named.ml`. Add a primitive only when the vocabulary genuinely lacks an operation (README §9, §15.1).

## Add a primitive (core change)
1. Add a constructor to `Policy.t` (or `Expr.t`) in both `.ml` and `.mli`, with typed input and output shapes.
2. If it needs a new collection type, give that type an abstract interface that protects its invariants, and declare it injective (`type !'c t`).
3. Handle it in `Check` (parameter and unit validation), `Eval` (semantics and trace step) and `Inspect` (printing and read set). The compiler's exhaustiveness warnings list every site.
4. Specify its semantics in `docs/semantics.md`, including evaluation order and errors.
5. State its laws and non-laws in `docs/algebra-laws.md`, with tests. A rewrite that targets it must say which equivalence it preserves (`≡`, `≈s`, `≈d`).
6. Record the decision in an ADR.
