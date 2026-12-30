# ADR 0002 — Typed symbolic policies and a separate validation pass

Status: accepted (2026-12-30); decision 2 (context expressions) superseded by [ADR 0005](0005-decision-vocabulary.md)

## Context
README §5 asks for policies as inspectable typed data, rejection of ill-shaped compositions, and explicit handling of invalid parameters and units, without exceptions on expected invalid input.

## Decisions

1. **Two private GADTs.** `Expr.t` (per-candidate expressions) and `Policy.t` (decision pipeline) are GADTs declared `private` in their interfaces: other code can pattern-match on them (inspection, future rewrites) but must build them through smart constructors.

2. **Context expressions.** `Expr.ctx` is a separate type for snapshot-only quantities (a literal or a snapshot feature). `Greedy_pack`'s budget is a `ctx`, evaluated once per evaluation. This replaces the README sketch's `int64` literal budget and makes a candidate-dependent global capacity unrepresentable (README §9). A `ctx` can also be lifted into a candidate expression (`Expr.ctx`, `Expr.snapshot`).

3. **Feature keys.** The smallest design that supports two domains: a record with namespace, name, scope (candidate or snapshot), value-type witness, unit, and a getter returning `'a option`. Identity is namespace + name + metadata, never the closure. No `Obj.magic`.

4. **Validation is a separate pass.** Constructors are total. `Check.policy` returns every structural problem as a typed error: negative `take` count, negative literal budget, comparison or cost/budget unit mismatch, and one feature name declared with different metadata. `Eval.run` accepts only `Check.checked`, so an unchecked policy cannot be evaluated. Alternative considered: `result`-returning constructors, which make every `>>>` chain unwrap results.

5. **What is static, what is dynamic.**
   - Static (OCaml types): value types (int vs bool; a Boolean cannot be a rank key) and collection shapes (`take 1 >>> rank []` does not compile).
   - Dynamic (`Check`): units, parameter signs, feature metadata consistency.
   - Not enforced: dimensional arithmetic and unit conversion (there is no arithmetic yet), purity of adapter getters (assumed by contract).

6. **Units.** `Measure.Unitless | Named of string`. Comparison operands must have equal declared units. An integer literal has no unit and adopts its partner's.

7. **Comparison constructor.** The README sketch has `Le` and `Eq_i`; the implementation uses one `Cmp of cmp * _ * _` with `cmp = Lt | Le | Eq | Ge | Gt`, which keeps inspection and checking uniform.

8. **Collection types are abstract and injective** (`type !'c t`), which the GADT indices require.

## Consequences
A future IR can serialize the private ASTs and feature identities without closures. Adding a primitive means adding a constructor and updating `Check`, `Eval` and `Inspect`; the compiler's exhaustiveness checks find every site.
