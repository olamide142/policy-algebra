# Extension guide

## Add a domain (no core changes)
1. Define your candidate and snapshot record types.
2. Declare one `Feature.candidate` per observation and one `Feature.snapshot` per context quantity, each with a namespace, name, value type and unit (`Value.Measure`). A getter returns `None` when a value is missing. Getters must be deterministic. Pass `~purity:Pure` only if a getter really has no effects: it lets read-reordering rewrites such as filter fusion apply (ADR 0017). Do not use the reserved namespaces `memory` and `outcome`.
3. Build a `Candidate_set` with `Candidate_set.of_list ~id`.
4. Compose policies from `Policy` and `Expr`, then run them with `Eval.check_and_run`, or `Check.policy` followed by `Eval.run` / `Eval.run_traced`.
5. Optionally, declare a `Contract` for each feature and build a `Registry`. In production, check policies with `Registry.check_policy` and inputs with `Registry.check_freshness`. In tests, wrap features with `Audit.candidate` / `Audit.snapshot` and assert that `Audit.violations` is empty ([feature-contracts.md](feature-contracts.md)). See `Inference_requests.contracts`.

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
7. If it is a new `lib/` module, add its `.cmi` to the compile-fail rule in `test/dune`.

## Add a stateful policy (no core changes)
1. Define your memory type, create a schema with `Memory.schema "name"` (no `.` in the name), and declare its cells in it with `Memory.register` (one value) or `Memory.table` (one value per candidate ID). A schema refuses a name twice. Accessors must be pure lenses (`Audit.lenses` can check them in tests); setters return a new memory.
2. Read domain features in the decision through `Env.lift` / `Env.lift_snapshot`, and memory through `Env.register` / `Env.table` (declare a table's default for missing entries explicitly). Do not write getters that read `env.memory` directly: they are classified as reading anything, which makes every composition containing them interfering (ADR 0017).
3. Write the decision as an ordinary policy, choose the `Outcome` summarizer matching its result type, and write the transition with `Transition.set`, `set_each`, `when_` and `all`. Transitions may read `Env.accepted`, `Env.selected_count` and `Env.was_selected`; decisions may not.
4. If something other than the decision changes the memory (an access, an arrival), add an event transition with `Stateful.on_event` and apply events with `Stateful.react`. See `examples/cache.ml`.
5. Check with `Stateful.check`, then run `Stateful.step` (keep the proposed memory only if you commit the decision) or `Stateful.simulate`. A numeric decision's output read in a transition (`Env.output ~measure`) must declare the decision's own unit (ADR 0018).
6. To combine stateful policies, build a `Compose` term, validate it with `Compose.check`, and run the checked value (ADR 0015).

See `examples/round_robin.ml`, `examples/rate_limiter.ml`, `examples/token_bucket.ml`, `examples/retry_backoff.ml` and `examples/cache.ml`.
