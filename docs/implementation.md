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

A **stateful** policy (`Stateful`, [ADR 0006](adr/0006-stateful-policies.md)) wraps this pipeline. It is not a new kind of policy:

```text
 Env.before snapshot memory ──► decide (an ordinary Policy.t over Env.t) ──► decision
                                                                               │ observe (Outcome.of_*)
 Env.after env outcome ───────► Transition.apply ──► proposed next memory ◄────┘
```

`Stateful.step` returns `(decision, proposed memory)`; the caller decides whether to keep the memory. `Stateful.simulate` is the reference loop that always keeps it. `Stateful.react` applies the policy's `on_event` transition to an event, such as a cache access, with no decision ([ADR 0008](adr/0008-event-transitions.md)). Transitions denote *deltas* that are committed separately. `Compose.par` (union, conflicts are errors) and `Compose.seq` (the second reads the first's writes) combine whole stateful policies; the formal semantics and laws are in [stateful-semantics.md](stateful-semantics.md) ([ADR 0012](adr/0012-stateful-composition.md)).

## 2. Module map

```mermaid
graph TD
  Wide --> Value
  Wide --> Interval
  Interval --> Analysis
  Registry --> Analysis
  Stateful --> Analysis
  Value --> Feature
  Value --> Error
  Feature --> Error
  Error --> Candidate_set
  Candidate_set --> Ranked
  Ranked --> Selection
  Ranked --> Allocation
  Ranked --> Packing
  Packing --> Policy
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
  Feature --> Memory
  Selection --> Outcome
  Allocation --> Outcome
  Verdict --> Outcome
  Memory --> Env
  Outcome --> Env
  Env --> Transition
  Check --> Transition
  Transition --> Stateful
  Eval --> Stateful
  Stateful --> Compose
  Cell --> Feature
  Cell --> Memory
  Feature --> Contract
  Contract --> Registry
  Stateful --> Registry
  Registry --> Audit
```

| Layer | Modules | Responsibility |
|---|---|---|
| Analysis | `Interval`, `Analysis` | the interval domain and the static range and arithmetic-safety analysis: verdicts, required checks, bit widths, memory invariants (ADR 0023) |
| Values | `Value`, `Wide` | `int64`/`bool` type witnesses, the unit algebra (`Measure`), checked arithmetic, exact rationals (`Value.Q`) and `mul_div` over an exact 128-bit intermediate (`Wide`, ADR 0022) |
| Observation | `Feature` | typed, named feature keys; getters supplied by adapters |
| Errors | `Error` | the single typed error variant |
| Outcomes | `Verdict` | `Accepted` / `Rejected` (with reason and violations) |
| Collections | `Candidate_set`, `Ranked`, `Selection`, `Allocation`, `Packing` | abstract types that own their invariants and the algorithms that preserve them |
| Syntax | `Expr`, `Policy` | private GADTs plus smart constructors |
| Analysis | `Inspect`, `Check` | printing, read sets, validation |
| Semantics | `Eval` | the reference interpreter and trace |
| Boundary | `Proposal` | decisions stamped with snapshot version and read set; staleness check |
| Library | `Named`, `Rewrite` | named policies; law-justified transformations |
| Contracts | `Contract`, `Registry`, `Audit` | what adapters promise about features; registry consistency, use checks, partiality, lineage, freshness; debug-mode audit of getters and memory lenses ([feature-contracts.md](feature-contracts.md)) |
| Identity | `Cell` | structured, schema-owned memory identities (ADR 0016) and read/write footprints (ADR 0017) |
| State | `Memory`, `Outcome`, `Env`, `Transition`, `Stateful`, `Compose` | declared memory cells; decision summaries; the stateful environment and its features; symbolic transitions and their deltas; step and reference simulator; composition of stateful policies |
| Formal model (outside `lib/`) | `formal/PolicyAlgebra/*.lean` | a Lean 4 model of `Memory`/`Transition`/`Compose`/`Stateful`, `Value`/`Expr`, `Interval`/`Analysis`, `Policy`/`Eval` and the collection modules, and `Value.uniform`, with machine-checked proofs of their laws; mapped module by module in [formal/correspondence.md](formal/correspondence.md) |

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

### 3.6 Checked arithmetic and a unit algebra (`Expr.Arith`, `Value.Measure`)
- **Addition and subtraction.** `Add` and `Sub` go through `Value.checked_add` / `checked_sub`, which detect overflow from operand and result signs.
- **Multiplication.** `Mul` goes through `Value.checked_mul`. It divides the wrapped product back by one operand and compares, after special-casing `min_int × −1`, where `Int64.div` itself wraps.
- **Division.** `Div_floor` and `Div_ceil` adjust the truncated quotient by the remainder's sign. The divisor is tested first, so a zero divisor is always `Division_by_zero`.
- **Errors.** Overflow is `Error.Overflow` with the expression and the candidate.
- **Units** ([ADR 0007](adr/0007-arithmetic-and-units.md)). A unit is a canonical sorted list of `(base, exponent)` pairs (`Measure.normalize`), so structural equality is unit equality. `Expr.measure` computes an expression's unit: additive operators take their operands' common unit (`Check` requires agreement), and multiplicative operators multiply or divide units, treating a literal as dimensionless.

### 3.7 Verdicts and proposals
`Guard`, `Accept` and `Reject` produce a `Verdict.t`, a plain variant (so it is injective and can index the `Policy` GADT). A rejection is a successful result. `Proposal` is a private record that only `Proposal.make` can build, so its version, policy text and read set always describe the evaluation that produced its decision.

### 3.8 Rewriting inside branches: a rank-2 mapper
`If` and `Both` contain whole sub-policies, with types different from the enclosing policy's. To apply a rewrite to them, `Rewrite` packages it as `{ f : 's 'a 'b. ... }`, a record with a polymorphic field. `descend` then applies it to each child at the child's own types.

### 3.9 One interpreter, optional trace (`Eval`)
`Eval.go` takes an `emit` callback. `run` passes a no-op and `run_traced` passes a collector local to that call. The decision logic is identical in both modes, and the trace is never part of the result that law tests compare.

`emit` receives a **thunk** (`unit -> step`), not a step. OCaml evaluates arguments eagerly, so passing a step would build it even when `run` discards it: printing every expression, and for `Filter` a per-candidate decision list. An earlier version did exactly that, with a quadratic membership test, costing 55 s for an untraced filter over 100 000 candidates. The filter trace is now a linear merge of the input and kept ID lists, which is valid because the kept list is an ordered subsequence. Property `T1` pins its content to the membership definition.

### 3.10 State as features over an environment (`Env`, `Memory`)
The state layer adds no policy constructors. A stateful decision is an ordinary `Policy.t` whose snapshot type is `Env.t = { snapshot; memory; outcome }`:
- **Domain features** are reused unchanged through `Feature.contramap` (`Env.lift`). They keep their identity, so read sets and conflict checks still see the same feature.
- **Memory cells** (`Memory.register`, `Memory.table`) are named, unit-carrying accessors into the adapter's own memory type, like features. `Env.register` and `Env.table` expose them as features in the `memory` namespace. A table's default for a missing entry is part of its declaration.
- **Outcome features** (`outcome` namespace) read the decision summary and return `None` while deciding. `Stateful.check` also rejects them in the decision statically (`Outcome_read_in_decision`), so phase confusion is reported before anything runs.

Every law, rewrite and check of the stateless algebra therefore applies to the decision step unchanged.

### 3.11 Simultaneous transitions (`Transition.apply`)
`apply` first evaluates every applicable right-hand side against the pre-step environment, producing a list of pending writes (a structured `Cell.t` plus a commit closure). Only then are the writes applied. So no right-hand side observes another's write, `all` is order-independent, a failing right-hand side leaves no partial write, and a cell written twice is detected by structural cell identity (`Conflicting_write`, ADR 0016). A register's value is a context expression, so a register write cannot depend on a candidate (`compile_fail/set_from_candidate.ml`); per-candidate writes use `set_each` on a table.

### 3.12 Contracts as data, audit as instrumentation (`Contract`, `Registry`, `Audit`)
A contract is a record keyed by feature name; the registry is an ordered list of them. Neither holds getters, so both can be printed and, later, serialized. Checks against a registry are a separate pass from `Check.policy`, so a policy is valid with no registry at all. The audit is the one deliberately impure module: `Feature.instrument` rewraps a getter under the same identity to call it twice and log violations in a mutable log. Evaluation itself is untouched, and the first answer is returned, so audited and unaudited runs agree (CT4).

### 3.13 Classification, not naming (`Feature.dependency`, `Cell`, `Env.footprint`)
Analyses never infer anything from a name. A feature's classification (purity and what it reads) is part of the feature value. The default is the conservative class, and only library code (`Env`) or an adapter that accepts the obligation (`~purity:Pure`, `Feature.Unsafe`) can assert more. Memory identities are structured values (`Cell.t`) owned by generative schemas, and printing them is only for display. Footprints are `Within locations | Unbounded`, and `Unbounded` makes every non-interference test fail, so unknown dependencies block the rewrites that need them (`fuse_filters`, `Compose.seq_to_par`). The full ledger of what is enforced where is in [stateful-semantics.md](stateful-semantics.md) §7.

### 3.14 Exact rationals over a wide intermediate (`Wide`, `Value.Q`, `Expr.Rat`)
Values stay 64-bit, and only intermediates are wide. `Wide` holds a sign and a 128-bit magnitude in two unsigned words. It is enough for a product of two 64-bit integers (magnitude ≤ 2¹²⁶) and for a sum of two such products. `Value.Q` keeps every rational in lowest terms with a positive denominator, so structural equality is numeric equality, and computes each result exactly before reducing it: it fails only when the *reduced* result does not fit. Rank keys are rationals; `Policy.asc e` wraps an integer as `e/1`, which preserves integer order exactly and prints unchanged, so no existing ranking or trace changed. Laws and evidence: [exact-arithmetic.md](exact-arithmetic.md).

### 3.15 Analyses prove, searches only refute (`Analysis`)
An analysis verdict is only as strong as its evidence. *Proven safe* comes only from the abstract interpretation: every reachable check is impossible. *Proven unsafe* comes only from a witness valuation that `Expr.eval_with` (the same evaluator as `Expr.eval`) confirms. Anything else is *inconclusive*, with every open check listed. The evaluator never consults an analysis and checks every operation; `required_checks` is the list a backend would have to keep. Facts carry their origin (contract, assumption, refinement) so `explain` can say why a range is what it is. Specification and proofs: [analysis.md](analysis.md).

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
| Arithmetic never wraps or rounds silently | `Value.checked_add` / `checked_sub` / `checked_mul` / `floor_div` / `ceil_div` | `AR1`, `AR2`, `M1`, `D1`–`D3`; `multiplication edge cases` |
| Rationals and `mul_div` are exact; only final results can overflow | `Wide`, `Value.Q`, `Value.mul_div` | `W1`, `W2`, `FX1`–`FX4`, `Q1`–`Q6` against a decimal oracle |
| Range analysis is sound: results in range, no failure at an impossible check, safe never fails | `Interval`, `Analysis` | `AN-S`, `AN-P`, `AN17` |
| Unsafe verdicts have real witnesses | `Analysis` search + `Expr.eval_with` | `AN-W` |
| Reported widths hold every computed value | `Analysis` widths | `AN-B` (decimal oracle), `AN16` |
| Rational rank keys follow the order of ℚ | `Value.Q.compare` in `Ranked` | `RK1`, `C17` |
| Units are consistent, including derived units | `Check` with `Expr.measure` and `Measure.normalize` | `U1`, `derived units check`, `token bucket rate must be per tick` |
| Untraced evaluation builds no trace data | `Eval` passes thunks to `emit` | `bench/bench.ml` (filter timings) |
| `if_` evaluates its condition once, then one branch | `Eval.go` (`If` case) | `IF1`–`IF4`, `if_ trace` |
| A guard never changes the selection | `Eval.go` (`Guard` case) | `G1` |
| A proposal describes its own evaluation | `Proposal.t` is private | `proposal version and staleness` |
| Transitions are simultaneous; a failed step writes nothing | `Transition.apply` (two phases) | `ST2`, `swap is simultaneous`, `failed transition writes nothing` |
| One write per cell per step | `Transition.apply` | `conflicting write`, `exclusive branches share a cell` |
| A decision never reads its own outcome | `Stateful.check`; outcome features are `None` while deciding | `decision may not read outcome` |
| A register write is snapshot-only | `Transition.set` takes a context expression | `compile_fail/set_from_candidate.ml` |
| Same inputs, same history | `Stateful.simulate` is pure | `ST1` |
| Composite steps are atomic, and conflicts are errors | `Transition.union`; `Compose.step_delta` commits once | `C10`, `T4`, `P1` |
| Sequential and simultaneous composition agree on non-interfering parts | `Transition.reads` / `writes`, `Compose.non_interfering` | `T5`, `P3` (laws in [stateful-semantics.md](stateful-semantics.md)) |
| Policies use only registered, consistent, deterministic features | `Registry.check_policy`, `Registry.validate` (optional) | `CT1`, `CT2`, `CT7` |
| `Missing_feature` only for features that may be missing | contracts plus `Registry.partial` | `CT6` |
| Getters are pure and in range; memory accessors are lenses (detected, not proved) | `Audit` (debug mode) | `CT4`, `CT5` |
| Multi-resource feasibility `A·x ≤ b` | `Packing.pack` (componentwise invariant), `Packing.verify` | `MR1`, `MR4` |
| Every execution goes through validation | abstract `checked` types in `Check`, `Stateful`, `Transition`, `Compose` | compile-fail `transition_unchecked`, `compose_unchecked` |
| Memory cells are identified structurally, per schema | `Cell`, `Memory.schema`, `Check.schema_conflicts` | `H1`–`H4` |
| Footprints are sound for arbitrary getters | `Feature.dependency` defaults, `Env` classifications, `Env.footprint` | `H5`, `H6`, `H8`, `P7` |
| Rewrites are sound for arbitrary getters | read-trace preservation; fusion gated on `Pure` | `H9`, `C15` |
| Units survive decision → outcome → memory | `Check.output_measure`, `Stateful.check` (`Output_unit_mismatch`) | `U2` |
| Composed components draw independent randomness | `Compose.check` (`Shared_stream`) | `R1` |
| An aggregate ranges over the right members and handles the empty case explicitly | `Policy.members` witness; `Min_or`/`Max_or` defaults | `AG1`, `compile_fail/count_wrong_members.ml` |
| An aggregate guard never changes its input | `Eval.go` (`Require` case) | `AG3` |
| Randomness is explicit and reproducible | `Expr.uniform` takes a context-expression seed; `Value.uniform` is stateless and specified | `RNG1`, known answers, `bandit replay is deterministic` |
| Random draws are unbiased | rejection below `2⁶⁴ mod bound` in `Value.uniform` | `RNG2`, `RNG3` |
| A numeric decision is snapshot-scoped and unit-checked | `Policy.Compute` takes a context expression; `Check` | `gain units are checked`, `PID1 PID2` |
| Event transitions are checked and applied like decision transitions | `Stateful.check`, `Stateful.react` | `event transitions are checked`, `react writes only the event's candidates`, `CA1`, `CA2` |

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
| Arithmetic | `test/arith_laws.ml`, `test/arith_examples.ml` | multiplication and division against independent definitions, unit group laws, and laws of the token bucket, retry and autoscaler examples |
| Randomness | `test/random_tests.ml` | known-answer vectors, range, bias, uniformity, independence (RNG1–RNG4), epsilon-greedy and bandit learning (EG1–EG4) |
| Aggregates | `test/aggregate_tests.ml` | aggregates against references (AG1, AG2), aggregate guards (AG3), quorum (QU1), unit checks, allocations |
| Numeric decisions | `test/numeric_tests.ml` | `compute` (N1, C8, trace), transitions reading the output, PID against a reference (PID1, PID2), autoscaler agreement (AS2) |
| Composition | `test/stateful_laws.ml` | transition laws T1–T8 and policy laws P1–P6 on random transitions with errors and conflicts; counterexamples C9–C11; randomness R1–R2 |
| Multi-resource | `test/packing_tests.ml` | laws MR1–MR7 against a reference; counterexamples C12–C14; static and run-time errors; trace; node admission example |
| Range analysis | `test/analysis_tests.ml` | soundness, witnesses, widths and refinement against concrete evaluation (AN-S, AN-W, AN-B, AN-P); verdicts AN1–AN19; limitations L1–L5 |
| Exact arithmetic | `test/rational_tests.ml` | wide intermediates, `mul_div`, rationals against an independent decimal bignum oracle; rational keys; DRF (DRF1–DRF2) |
| Hardening | `test/hardening_tests.ml` | identity collisions (H1–H4), dependency classification and blocked rewrites (H5–H9, C15), randomness (R3–R5) |
| Pipelines (experimental) | `test/pipeline_sketch.ml` | typed stateful pipeline prototype, laws PL1–PL3 (ADR 0021) |
| Contracts | `test/contract_tests.ml` | registry consistency, use checks, partiality, lineage, freshness, getter and lens audits, inference registry |
| Events | `test/cache_tests.ml` | `react`, and LRU/LFU caches against reference caches (CA1, CA2) |
| State | `test/stateful_tests.ml` | transition semantics, phase separation, defaults, and laws ST1–ST5 (replay, simultaneity, round-robin fairness, GCRA against a reference and its burst bound) |
| Non-laws | `test/counterexamples.ml` | property 17: concrete witnesses that plausible transformations differ |
| Typing | `test/compile_fail/` | ill-shaped policies must not compile; a positive control must. The rule in `test/dune` lists every library module's `.cmi` as a dependency, so add new modules there. |
| Conformance | `test/conformance/gen.ml` + `formal/scripts/Conformance.lean` | the OCaml implementation against the Lean model's definitions, on seeded random and boundary cases: arithmetic, rationals, rounding, expression evaluation, the analysis's checks, ranges and widths, transitions, typed policies, stateful compositions with tables and events, and the random draw bit for bit. Not run by `dune test`; run by `make -C formal conformance` ([formal/conformance.md](formal/conformance.md)) |

Property tests print their seed. Rerun one with `QCHECK_SEED=<n> dune test --force`.

When changing core code, also check that the tests can fail: temporarily break the behavior (in a scratch copy) and confirm a test fails. The mutations used so far are recorded in the commit history and in ADR 0004's evidence.

## 8. Coding conventions

- `.mli` files carry the contract (guarantees, errors, limits) as `(** … *)` doc comments. `.ml` files carry `(* … *)` comments explaining *why* the code is written the way it is: an invariant, an evaluation-order rule, or a typing trick. They do not narrate what each line does.
- No exceptions for expected invalid input; return `Error.t`.
- No global mutable state, clock, randomness or `Obj.magic` in `lib/`. Mutable state is allowed only when it is local to one call.
- Integer comparison goes through `Int64.compare`, and rank keys through `Value.Q.compare`. Never negate or subtract to reverse an order.
- Run `dune fmt` before committing. Formatting is pinned to ocamlformat 0.30.0.

## 9. Known limitations (after formal milestones M1–M4)

- **Missing:**
  - rationals are expression values only: there are no rational features, memory cells or decision outputs, and no fixed-point type with the scale in the type (ADR 0022);
  - the range analysis is non-relational and treats contracts as independent; relational invariants (DRF's usage) are not shown ([analysis.md](analysis.md) §9);
  - one event kind per policy, with no event payloads beyond the candidates involved and no delayed feedback tied to an earlier decision (ADR 0008);
  - multi-resource packing is greedy selection only: no optimization, no placement across many bins, no divisible resources ([multi-resource.md](multi-resource.md)); fair share is expressed as progressive filling (`examples/drf.ml`), not as a closed-form allocation;
  - `Verdict` is two-valued; no Permit / Deny / Not_applicable / Indeterminate or combining operators;
  - aggregates (count, sum, min, max; ADR 0010) are policy outputs and guards, not expressions, so a ranking cannot use a candidate's share of a total; there are no vector outputs (ADR 0009);
  - randomness is uniform integers from explicit seeds (ADR 0011); there is no semantics over distributions (exact action probabilities), and draws are not cryptographic;
  - no serialization or portable IR (on hold until the formal milestones are reviewed); no memory schema versioning.
- **Limited:**
  - units have no conversion between base units and no instant/duration distinction;
  - `Inspect.features` over-approximates the read set under short-circuiting and branches;
  - `Proposal.validate` checks only the snapshot version; a proposal does not yet carry a stateful step's proposed memory;
  - conflict detection in a transition is quadratic in the number of writes.
- **External review:** findings and their status are tracked in [review-notes.md](review-notes.md).
- **Assumed, not proved** (assumptions A1–A6, [stateful-semantics.md](stateful-semantics.md) §7): memory lens laws; truth of adapter-declared classifications (`~purity:Pure`, `Feature.Unsafe`); deterministic getters; feature contracts; summarizers that do not rescale numbers; seeds that are not adversarial. `Audit` can detect some violations in a run but cannot prove their absence.
- **Machine-checked proofs cover a model, not the code.** D1–D5, L1–L2, T1–T8, P1–P7, the arithmetic laws, the interval domain, S1 (also node by node), S2, S3, V1, V2, W1 for expressions, the pure policy laws and per-cell memory invariants are proved in Lean about a model of the semantics ([formal/README.md](formal/README.md), ADRs [0024](adr/0024-formal-verification.md), [0025](adr/0025-policy-formalization.md)). The correspondence between that model and the OCaml code is tested by the conformance tests, not proved. W1 for policies, the witness search, the transition walk of `Analysis.transition`, and the remaining stateful claims (R1–R5, H1–H9, C12–C15) carry hand-written proofs, sketches and property tests ([ADR 0020](adr/0020-evidence-and-assumptions.md), [formal/ledger.md](formal/ledger.md)).
- **The policy analysis loses precision at context sites.** Context expressions are analysed under the snapshot's environment, which filters do not refine (ADR 0025, C18). Their path still records the earlier filters, so the witness search can miss a failure that occurs when no candidate passes: such sites are Inconclusive rather than Proven unsafe ([analysis.md](analysis.md) §5).
- **Schema identities are process-local** (generative ids); a portable format needs stable ones.
- **Static analysis is coarse:** read and write sets are per cell name (a table is one cell), so the composition laws' side conditions are sufficient, not necessary.
