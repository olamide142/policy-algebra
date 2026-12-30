# ADR 0005 — Phase 5a: completing the decision vocabulary

Status: accepted (2026-12-30)

## Context
After v0.1 the algebra could rank, filter, select and pack, but it could not compute derived features (waiting time, slack, best-fit residuals), branch on context, keep a rejected set, refuse a decision explicitly, or stamp a decision for validation. README §6.2, §6.4, §6.6 and §7.6 list these as "Next". The goal was to add them with as few new concepts as possible, and to measure what they unlock against the §15 benchmark ([generality.md](../generality.md)).

## Decisions

1. **Context expressions are expressions over an abstract `scope` type.** This replaces ADR 0002's separate two-constructor `ctx` GADT. `('s, 'a) Expr.ctx = ('s, Expr.scope, 'a) Expr.t`, and `scope` has no public values. A candidate feature is declared for some other candidate type, so it cannot appear in a context expression: the type checker enforces "snapshot only" (`compile_fail/candidate_in_condition.ml`). Context expressions gain every operator (comparisons, logic, arithmetic) without a duplicated language. Snapshot features become a constructor (`Snapshot`) usable in both scopes.

2. **Checked arithmetic: `Add`, `Sub`, `Min`, `Max`.** Overflow is `Error.Overflow`, never wraparound. Operands must have equal declared units, and the result carries that unit. Multiplication and division are deferred: they need unit products or quotients and a rounding rule, which name-only units cannot express.

3. **`If` branches on a context predicate**, evaluated once. Only the chosen branch runs. Both branches have the same type.

4. **`Both`, `Fst`, `Snd`: a sequential product.** `partition p` is derived as `both (filter p) (filter (not_ p))` rather than added as a primitive (README §9: add a primitive only for a missing operation).

5. **`Verdict`: a two-valued outcome (`Accepted` / `Rejected` with reason and violations), produced by `Guard`, `Accept` and `Reject`.** A rejection is a successful evaluation, not an error. `Guard` checks a per-candidate predicate on a *selection* and never searches for an alternative, which makes README §8.3's select-then-guard non-law explicit in the types. Aggregate guards (for example "at least k selected") and the four-valued authorization outcome (§15.6: Permit / Deny / Not_applicable / Indeterminate) are deliberately not attempted here.

6. **`Proposal`.** A decision plus the snapshot version (a context expression, evaluated against the same snapshot), the policy's printed form, its read set and the trace. `Proposal.validate` checks the version against the current one (`Stale_snapshot`). Resource re-validation and commit stay outside the core.

7. **Compile-failure harness dependencies.** The `test/compile_fail` rule now declares every library module's `.cmi` as a dependency instead of reading `_build/install`, which a fresh checkout running only `dune test` had not built. New `lib/` modules must be added to that list; if one is missing, the positive control fails.

## Consequences
- **Source compatibility:** code built with `Expr.ctx_int` / `Expr.ctx_field` / `Expr.ctx` still compiles. Pattern matches on the old `Ctx_int` / `Ctx_field` constructors do not.
- **Rewrites:** every rewrite now also applies inside `if_` and `both` branches, through a rank-2 polymorphic `mapper`. A new rewrite, `fold_conditions`, removes constant conditions.
