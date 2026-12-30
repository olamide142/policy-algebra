# Implementation guide

How the v0.1 code is put together, and why. Read this before changing `lib/`. What the library *means* is specified in [semantics.md](semantics.md), its laws in [algebra-laws.md](algebra-laws.md), and the decisions behind it in [adr/](adr/). This document explains how the code realizes them.

**Keep this file current.** When a module, invariant, evaluation rule or test layer changes, update the matching section here in the same commit.

## 1. The shape of the system

A policy is a value, built ahead of time and inspected or rewritten before it runs. Running it is a pure function:

```text
 adapter code                 library                                    caller
 ────────────                 ───────                                    ──────
 records + Feature.t ──► Expr / Policy constructors ──► Policy.t
                                                          │
                                                     Check.policy ──► Error.t list
                                                          │ ok
                                                     Check.checked
                                                          │
 snapshot + Candidate_set ─────────────────────────► Eval.run ──► decision | Error.t
                                                          │            (a Verdict.t when the
                                                          │             policy ends in a guard)
                                                     Proposal.make ──► decision + snapshot version
                                                                       + read set + trace
                                               (Inspect, Rewrite read and transform Policy.t)
```

Building a policy evaluates nothing. Checking finds every structural problem. Evaluation is deterministic, reads features through declared getters, and returns a proposal; it never mutates or commits anything.

## 2. Module map

```mermaid
graph TD
  Value --> Feature
  Value --> Error
  Feature --> Error
  Error --> Candidate_set
  Candidate_set --> Ranked
  Ranked --> Selection
  Ranked --> Allocation
  Value --> Allocation
  Verdict --> Policy
  Feature --> Expr
  Error --> Expr
  Expr --> Policy
  Candidate_set --> Policy
  Selection --> Policy
  Allocation --> Policy
  Policy --> Inspect
  Inspect --> Check
  Check --> Eval
  Inspect --> Eval
  Policy --> Named
  Policy --> Rewrite
  Eval --> Proposal
```

| Layer | Modules | Responsibility |
|---|---|---|
| Values | `Value` | `int64`/`bool` type witnesses, units (`Measure`), checked addition |
| Observation | `Feature` | typed, named feature keys; getters supplied by adapters |
| Errors | `Error` | the single typed error variant |
| Outcomes | `Verdict` | `Accepted` / `Rejected` (with reason and violations) |
| Collections | `Candidate_set`, `Ranked`, `Selection`, `Allocation` | abstract types that own their invariants and the algorithms that preserve them |
| Syntax | `Expr`, `Policy` | private GADTs plus smart constructors |
| Analysis | `Inspect`, `Check` | printing, read sets, validation |
| Semantics | `Eval` | the reference interpreter and trace |
| Boundary | `Proposal` | decisions stamped with snapshot version and read set; staleness check |
| Library | `Named`, `Rewrite` | named policies; law-justified transformations |

Dependencies point one way. No core module imports an example, and nothing in `lib/` knows what a request, job, memory or money is.

## 3. Techniques used, and where

### 3.1 GADTs for typed syntax (`Expr`, `Policy`)
Each constructor states its result type: `Cmp : cmp * int64 expr * int64 expr -> bool expr`, and `Take : int -> (Ranked → Selection) policy`. The OCaml type checker then rejects ill-typed expressions (a Boolean rank key) and ill-shaped pipelines (`take 1 >>> rank []`). `test/compile_fail/` proves those rejections.

Functions over a GADT are annotated `type s a b. …` (locally abstract types). Matching a constructor then *refines* the types inside that branch. For example, in `Eval.go`, matching `Filter` tells the compiler the input is a `Candidate_set.t`.

### 3.2 Private types (`Expr.t`, `Expr.ctx`, `Policy.t`, `Policy.key`)
The interfaces declare these types `private`. Other modules can pattern-match on them (for inspection and rewriting) but must build them through the smart constructors. Today the constructors are total. Making the types private keeps the option of adding construction-time normalization later without breaking callers.

### 3.3 Abstract, injective collections
`Candidate_set.t`, `Ranked.t`, `Selection.t` and `Allocation.t` are abstract, declared `type !'c t`.
- **Abstract** means only their own module can create values, so each invariant is enforced in exactly one place (table in §4).
- **Injective** (`!`) is required by the GADT indices: the compiler must be able to deduce `'c = 'd` from `'c Ranked.t = 'd Ranked.t`. Without it, `Policy.t` is rejected, and rewrite patterns such as `Then (Rank _, Take 1)` would not type-check.

### 3.4 Validation as a separate pass with an abstract witness (`Check`)
`Check.policy` returns an abstract `checked`, and `Eval.run` accepts only that type. Internally `checked` is just `Policy.t`; the guarantee comes from the interface. This keeps constructors total, so `>>>` chains need no `result` plumbing, while still making unchecked evaluation impossible.

### 3.5 Snapshot-only expressions via an abstract scope (`Expr.ctx`)
`('s, 'a) Expr.ctx` is `('s, Expr.scope, 'a) Expr.t`: ordinary expressions whose candidate type is `scope`, an abstract type with no public values.
- **Why it is safe.** A candidate feature has the adapter's own candidate type, so it cannot appear where `scope` is required. "Snapshot only" is therefore a type error, not a runtime check (`compile_fail/candidate_budget.ml`, `candidate_in_condition.ml`).
- **What it allows.** Snapshot features (`Expr.snapshot`) are polymorphic in the candidate type and work in both scopes. Context expressions get comparisons, logic and arithmetic for free.
- **How it is evaluated.** The evaluator runs a context expression with a private `Scope` value as its "candidate" (`Expr.eval_ctx`). `Ctx e` lifts one into a candidate expression.
- **Where it is used.** A packing budget, an `if_` condition and a proposal's version are context expressions, each evaluated once.

### 3.6 Checked arithmetic (`Expr.Arith`)
`Add` and `Sub` go through `Value.checked_add` / `checked_sub`, which detect overflow from operand and result signs. Overflow is `Error.Overflow` with the expression and candidate. `Min` and `Max` compare and cannot fail. `Check` requires the two operands to share a declared unit, and the result carries it (`Expr.measure`).

### 3.7 Verdicts and proposals
`Guard`, `Accept` and `Reject` produce a `Verdict.t`, a plain variant (so it is injective and can index the `Policy` GADT). A rejection is a successful result. `Proposal` is a private record that only `Proposal.make` can build, so its version, policy text and read set always describe the evaluation that produced its decision.

### 3.8 Rewriting inside branches: a rank-2 mapper
`If` and `Both` contain whole sub-policies, with types different from the enclosing policy's. To apply a rewrite to them, `Rewrite` packages it as `{ f : 's 'a 'b. ... }`, a record with a polymorphic field. `descend` then applies it to each child at the child's own types.

### 3.9 One interpreter, optional trace (`Eval`)
`Eval.go` takes an `emit` callback. `run` passes a no-op and `run_traced` passes a collector local to that call. The decision logic is identical in both modes, and the trace is never part of the result that law tests compare.

## 4. Where each invariant lives

| Invariant | Enforced by | Checked by tests |
|---|---|---|
| Candidate IDs are distinct | `Candidate_set.of_entries` (only constructor) | `primitives/duplicate ids` |
| Filtering keeps a subsequence, in order | `Candidate_set.filter` | properties 3, 4 |
| Ranking is a strict total order; ties broken by ID | `Ranked.compare_keyed` | properties 7, 9; unit tests |
| Keys are evaluated once per candidate, before sorting | `Ranked.rank` (two phases) | `R1` (same first error as `best`) |
| Descending order never negates values | `Ranked.compare_keys` swaps arguments | `rank extreme int64 values`; mutation test |
| A selection is a prefix of a ranking | `Selection.take`, `Selection.best` | properties 1, 2, 10, 11 |
| `0 ≤ used ≤ budget`, `used + remaining = budget` | `Allocation` stores `remaining`; derives `used` | property 12; `Allocation.verify` |
| Every packing cost is evaluated | `Allocation.greedy_pack` never stops early | `costs checked after budget exhausted` |
| Units agree; parameters nonnegative; feature metadata consistent | `Check` | composition and feasibility unit tests |
| Shapes compose | GADT indices | `test/compile_fail/` |
| Context expressions read only the snapshot | `Expr.scope` is abstract | `compile_fail/candidate_in_condition.ml` |
| Arithmetic never wraps | `Value.checked_add` / `checked_sub` | `AR1`, `AR2`; `checked overflow` |
| `if_` evaluates its condition once, then one branch | `Eval.go` (`If` case) | `IF1`–`IF4`, `if_ trace` |
| A guard never changes the selection | `Eval.go` (`Guard` case) | `G1` |
| A proposal describes its own evaluation | `Proposal.t` is private | `proposal version and staleness` |

## 5. Walkthrough: one evaluation

The README §12.3 example, as executed by `examples/inference_demo.exe`:

```ocaml
filter Expr.(le (field memory) (int 5L)) >>> rank [ desc (Expr.field priority) ] >>> take 1
```

1. **Construction.** The smart constructors build `Then (Then (Filter (Cmp (Le, Field memory, Int 5)), Rank [desc priority]), Take 1)`. Nothing is evaluated.
2. **Check.** `node_errors` walks the tree:
   - The comparison has units `memory_unit` and none (the literal), so they are compatible.
   - `Take 1` is nonnegative.
   - `conflicts` finds no name declared twice with different metadata.

   The result is `Ok checked`.
3. **Eval, `Filter`.** `Candidate_set.filter` evaluates the predicate for A, B, C, D in order. `Expr.eval` reads `memory` through the adapter's getter and compares with `Int64.compare`. Result: `B, C`, recorded as a `Filtered` step.
4. **Eval, `Rank`.** `Ranked.rank` first evaluates `priority` for B (3) and C (8). It then sorts the cached keys descending, ties by ID: `C, B`.
5. **Eval, `Take 1`.** `Selection.take` keeps the prefix: `C`.
6. **Result.** `Ok` with selection `C`, plus the trace steps when traced.

If a getter returned `None` at step 3, `Candidate_set.filter` would stop and the result would be `Error (Missing_feature …)`, with the steps completed so far.

## 6. Rewrites

`Rewrite` functions have type `(s, a, b) Policy.t -> (s, a, b) Policy.t`, so the compiler checks that a rewrite keeps input and output types. The adjacent-stage rewrites expect a right-associated chain, which `simplify` produces first. Each function's documentation names the equivalence it preserves; see [algebra-laws.md](algebra-laws.md).

## 7. Tests: what each layer is for

| Layer | File | Purpose |
|---|---|---|
| Unit and edge cases | `test/primitive_tests.ml`, `test/feasibility_tests.ml` | each primitive's table of inputs, outputs and errors |
| Acceptance and composition | `test/composition_tests.ml` | the exact §10.1 fixture in both domains, the §12.3 trace, checking, inspection |
| Primitive properties | `test/properties.ml` | README §12.2 properties 1–4, 7–13, 15, 16 against independent plain-OCaml references |
| Laws | `test/law_properties.ml` | properties 5, 6, 14 and laws F1–F5, R1, B1; rewrites on random typed pipelines, including predicates that fail |
| Operators | `test/operator_tests.ml`, `test/operator_laws.ml` | arithmetic, `if_`, product and partition, guards, proposals, named policies, rewrites inside branches |
| Non-laws | `test/counterexamples.ml` | property 17: concrete witnesses that plausible transformations differ |
| Typing | `test/compile_fail/` | ill-shaped policies must not compile; a positive control must. The rule in `test/dune` lists every library module's `.cmi` as a dependency, so add new modules there. |

Property tests print their seed. Rerun one with `QCHECK_SEED=<n> dune test --force`.

When changing core code, also check that the tests can fail: temporarily break the behavior (in a scratch copy) and confirm a test fails. The mutations used so far are recorded in the commit history and in ADR 0004's evidence.

## 8. Coding conventions

- `.mli` files carry the contract (guarantees, errors, limits) as `(** … *)` doc comments. `.ml` files carry `(* … *)` comments explaining *why* the code is written the way it is: an invariant, an evaluation-order rule, or a typing trick. They do not narrate what each line does.
- No exceptions for expected invalid input; return `Error.t`.
- No global mutable state, clock, randomness or `Obj.magic` in `lib/`. Mutable state is allowed only when it is local to one call.
- Integer comparison goes through `Int64.compare`. Never negate or subtract to reverse an order.
- Run `dune fmt` before committing. Formatting is pinned to ocamlformat 0.30.0.

## 9. Known limitations (after Phase 5a)

- **Missing:**
  - no state across evaluations: counters, history, cursors, timers (README track R3; the largest gap in [generality.md](generality.md));
  - no multiplication, division or fixed-point arithmetic;
  - one resource only;
  - `Verdict` is two-valued; no Permit / Deny / Not_applicable / Indeterminate or combining operators;
  - guards are per-candidate only, with no aggregate guards such as "at least k selected";
  - no serialization or portable IR.
- **Limited:**
  - units are checked by name equality only (no instant/duration distinction);
  - `Inspect.features` over-approximates the read set under short-circuiting and branches;
  - `Proposal.validate` checks only the snapshot version.
- **Assumed, not checked:** purity of adapter getters.
