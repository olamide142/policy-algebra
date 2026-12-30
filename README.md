# Policy Algebra

**A typed, compositional framework for reusable decision policies**

FFS Advanced Computing · Research prototype · Design specification v0.1

> **Status:** This document is an implementation brief for a new project. It describes the intended behavior, architecture, initial scope, and research questions; it does not claim that any of the proposed components already exist or that the proposed algebra is novel.

> **Implementation status (2026-12-31):** Phases 0–4 are implemented, plus Phase 5a (checked arithmetic, conditionals, products, guards and proposals; [ADR 0005](docs/adr/0005-decision-vocabulary.md)) and Phase 5b, the first slice of track R3 (stateful policies: declared memory, symbolic simultaneous transitions and a deterministic simulator; [ADR 0006](docs/adr/0006-stateful-policies.md)) and Phase 5c (multiplication, explicit-rounding division and a unit algebra; [ADR 0007](docs/adr/0007-arithmetic-and-units.md)) and Phase 5d (event-driven transitions for LRU and LFU; [ADR 0008](docs/adr/0008-event-transitions.md)) Phase 5e (numeric decisions, PID; [ADR 0009](docs/adr/0009-numeric-decisions.md)) Phase 5f (aggregates and aggregate guards, quorum; [ADR 0010](docs/adr/0010-aggregates.md)) Phase 5g (explicit seeded randomness, epsilon-greedy bandit; [ADR 0011](docs/adr/0011-explicit-randomness.md)) Phase 6a (formal semantics of stateful composition; [docs/stateful-semantics.md](docs/stateful-semantics.md), [ADR 0012](docs/adr/0012-stateful-composition.md)) Phase 6b (feature contracts, registry and audit; [docs/feature-contracts.md](docs/feature-contracts.md), [ADR 0013](docs/adr/0013-feature-contracts.md)) Phase 6c (multi-resource packing; [docs/multi-resource.md](docs/multi-resource.md), [ADR 0014](docs/adr/0014-multi-resource-packing.md)) and a semantic hardening phase (checked execution, structured memory identities, sound dependency classification, units across steps, stochastic semantics, an assumption ledger; ADRs [0015](docs/adr/0015-checked-execution.md)–[0021](docs/adr/0021-typed-pipelines.md)). Phase 7a added exact rationals and fixed-point rescaling ([docs/exact-arithmetic.md](docs/exact-arithmetic.md), [ADR 0022](docs/adr/0022-exact-arithmetic.md)), and Phase 7b a static range and arithmetic-safety analysis with bit widths ([docs/analysis.md](docs/analysis.md), [ADR 0023](docs/adr/0023-range-analysis.md)). Formal verification milestones M1–M4 are done in Lean 4 with Mathlib, under `formal/` ([docs/formal/README.md](docs/formal/README.md), ADRs [0024](docs/adr/0024-formal-verification.md) and [0025](docs/adr/0025-policy-formalization.md)). Machine-checked **about a Lean model** of the semantics:
> - the delta and transition laws, and the stateful composition laws P1–P7;
> - checked integer, rational and fixed-point arithmetic;
> - the typed policy semantics and its laws (ranking, selection, packing, verdicts);
> - the soundness, safety, witness and width theorems of the range analysis, for expressions and for policies, including the node-by-node form that justifies removing individual checks;
> - memory invariants across epochs.
>
> M4 found and fixed an unsoundness in the policy analysis (counterexample C18). The [theorem ledger](docs/formal/ledger.md) gives each law's status. The OCaml code is a tested implementation: cross-language conformance tests check it against the model, including policies, stateful compositions and the random draw bit for bit, and that agreement is tested, not proved. Other laws carry hand-written proofs, sketches and property tests ([ADR 0020](docs/adr/0020-evidence-and-assumptions.md)). The portable IR is on hold; a proposal is in [docs/proposals/portable-ir.md](docs/proposals/portable-ir.md). Findings of an external review and their status are in [docs/review-notes.md](docs/review-notes.md). Coverage of the §15 benchmark is tracked in [docs/generality.md](docs/generality.md). v0.1 is not tagged pending owner review. Laws, proof sketches and counterexamples are in [docs/algebra-laws.md](docs/algebra-laws.md) and [docs/feasibility.md](docs/feasibility.md). How the code is built is explained in [docs/implementation.md](docs/implementation.md); build and test commands are in [docs/development.md](docs/development.md), the reference semantics in [docs/semantics.md](docs/semantics.md), and the decisions that refine this brief in [docs/adr/](docs/adr/). Deviations from the sketches below: the packing budget is a snapshot-only context expression rather than an integer literal; validation is a separate `Check` pass that evaluation requires; comparisons are one `Cmp` constructor; a `Best` primitive (linear-scan top-1) is added as the target of the R1 rewrite; there is no `contract.ml` yet.

## 1. Project mandate

Build a domain-independent library for describing, composing, inspecting, validating, interpreting, and eventually optimizing executable decision policies.

The project starts with a deceptively simple observation: many apparently different decisions are built from the same small computational mechanisms.

- FIFO chooses according to insertion order.
- Shortest job first chooses according to minimum processing-time estimate.
- Earliest deadline first chooses according to minimum deadline.
- Priority scheduling chooses according to priority.
- Cheapest feasible procurement chooses according to cost, subject to budget and eligibility.
- Resource allocation chooses combinations of candidates subject to capacity.
- An execution scheduler chooses among competing orders according to timing, urgency, inventory, and constraints.

These are not necessarily six unrelated algorithms. Many are instances of a more general construction:

```text
Observe → Extract features → Determine eligibility → Rank → Select → Validate → Propose
```

The library should expose these smaller operations, define precisely what they mean, and allow them to be composed into larger decision systems. It must distinguish the **meaning of a decision** from its domain, representation, execution algorithm, and hardware implementation.

### Main research question

**Can we develop a typed algebra of decision-policy primitives in which valid compositions are easy to express, invalid compositions are rejected or carefully diagnosed, and valid transformations can be justified mathematically?**

The long-term programme investigates policy formalization, composition, feasibility, adaptation, compilation, and heterogeneous execution. This repository initially concentrates on the first three, with a small reference interpreter that establishes observable semantics.

A companion **generality question** frames the long-term programme: can a *relatively small, mathematically coherent* set of primitives, types and composition operators construct a substantial range of decision policies — scheduling, caching, admission, routing, authorization, control and coordination — without the core degenerating into a catalogue of application-specific algorithms? Hand-coding every known policy in OCaml is trivially possible and is not the goal. Section 15 defines a taxonomy and benchmark for measuring progress on this question; it does not expand the MVP scope.

### Initial deliverable

A small OCaml library which can:

1. Express policies as immutable data (a typed abstract syntax tree), not just opaque callbacks.
2. Construct reusable primitives for observation, predicates, ordering, selection, and resource-constrained packing.
3. Interpret those policies against immutable snapshots.
4. Represent selected, unselected, rejected, and invalid decisions explicitly.
5. Explain its outputs and test policy laws under stated assumptions.
6. Demonstrate that common schedulers are compositions of a shared vocabulary.
7. Provide adapters for two deliberately different illustrative domains.
8. Establish a foundation for a policy intermediate representation (IR), optimizer, adaptive runtime, and future Rust/Hardcaml backends.

Do not build a production inference runtime, exchange connector, trading system, hardware accelerator, or general-purpose optimizer in the first release.

---

## 2. Language decision: OCaml first, Rust later

### Recommendation

Use **OCaml as the reference implementation of the algebra and typed front end**. Use Rust later, if required, to execute a stable policy IR inside systems such as Ola-RT or OLOWO.

Both languages support algebraic data types (ADTs) and exhaustive pattern matching. OCaml is especially attractive for the initial research because it makes recursive variants, polymorphic ADTs, generalized algebraic data types (GADTs), modules, and typed interpreters natural to explore. It also aligns with the existing Hardcaml learning and hardware-design programme.

| Requirement | OCaml | Rust |
|---|---|---|
| Recursive symbolic expressions | Excellent fit | Enums plus indirection work well |
| Typed embedded DSL | GADTs and polymorphic constructors are a strong fit | Enums, generic types, traits and phantom markers; several designs possible |
| Semantic interpreters and program transformations | Excellent fit | Feasible; may require more ownership/typing ceremony |
| Low-latency production integration with Ola-RT | Possible through a boundary | Native fit |
| Hardcaml elaboration and circuit-generation research | Native OCaml ecosystem | Requires integration boundary or code generation |
| Resource ownership, explicit concurrency and deployment | Available with appropriate design | Strong default fit |
| Existing FFS architecture | Good research/compiler layer | Good systems/runtime layer |

**Do not introduce two complete implementations now.** A duplicated OCaml and Rust implementation before the semantics are settled will create unnecessary maintenance and parity problems.

Suggested progression:

```text
OCaml typed DSL & reference interpreter
          ↓
Validated, versioned, language-neutral Policy IR
          ↓
Rust interpreter / optimized executor (later, if measured need)
          ↓
CPU, GPU and FPGA lowerings (later)
```

Rust would be a defensible first choice if immediate production integration into Ola-RT were the dominant goal. It is not the dominant goal of this prototype: semantic research, compositionality, and a compact executable specification are.

If an implementation agent discovers a concrete OCaml limitation, record the issue and alternatives in an architecture decision record (ADR), rather than silently replacing the language.

### Toolchain

- OCaml 5.x; select and document a compatible concrete toolchain when initializing the repository.
- Dune for build/test.
- opam for dependency management.
- Prefer the standard library for the core until a dependency is justified.
- Use a maintained OCaml test framework and property-based testing tool (for example, Alcotest and QCheck) if compatible with the selected toolchain; document the selected versions.
- Keep formatting consistent (e.g. ocamlformat).
- No mandatory network service, native FFI, database, broker, or GPU requirement for the MVP.

Provide reproducible setup commands, a dependency manifest, and documented test commands in the implemented repository. Do not invent version numbers or claim successful builds that have not been run.

---

## 3. Conceptual model

### 3.1 Distinguish five related concepts

| Concept | Definition | Example |
|---|---|---|
| Observation | Information available to a decision | Current queue, free memory, timestamp |
| Feature | Typed value extracted or computed from an observation/candidate | Arrival sequence, deadline, predicted cost |
| Primitive | Small typed operation with defined semantics | Compare, filter, rank, select minimum |
| Policy | An executable mapping from context and input to a decision or proposal | Select highest-priority feasible request |
| Mechanism | How a policy result is executed | Heap-based scheduler, order gateway, GPU kernel |

A primitive is often not itself a complete externally meaningful policy. A feature is not automatically a policy, and a predicate is not a resource allocator. A mechanism may implement a policy, but is not the policy's mathematical specification.

### 3.2 FIFO is a composition, not the atomic foundation

The relevant general primitive is **ascending order over an ordinal feature**. FIFO is a named construction that uses queue insertion sequence.

```text
FIFO     := rank ascending enqueue_sequence |> take 1
LIFO     := rank descending enqueue_sequence |> take 1
SJF      := rank ascending estimated_duration |> take 1
EDF      := rank ascending deadline |> take 1
Priority := rank descending priority |> take 1
```

In real systems FIFO means insertion order into a particular queue or ordering authority, not necessarily the lowest wall-clock arrival timestamp. Timestamps can tie, be skewed, arrive out of order, or come from different clocks. Preserve an explicit enqueue sequence and deterministic tie-breaking.

Keep concepts such as **shortest processing time**, **shortest remaining processing time**, **earliest deadline**, **longest waiting time**, and **least slack** distinct. Their features, assumptions, and implications differ. Likewise, a heap is one implementation of ranking, not a semantic primitive.

One goal of the library is that the same ranking language can rank inference requests, logistics jobs, network packets, or abstract trade proposals without changes to its core semantics.

### 3.3 Policy computation

For an immutable domain snapshot s, policy input x, and configuration θ:

```math
P(s, x; \theta) = y
```

The policy may produce a filtered candidate set, fully ranked collection, subset selection, allocation proposal, or other typed output. A policy evaluator is a computation, not an irreversible device or external-market action.

For future stateful policies:

```math
P(s_t, x_t, m_t; \theta_t, \xi_t)
   = (y_t, m'_t, d_t)
```

- m: policy-local memory (not the authoritative domain state).
- ξ: explicit randomness.
- d: diagnostics.
- m': proposed policy-local update.

The MVP deliberately implements only deterministic, stateless, pure evaluation relative to its immutable snapshot and input. It must not mutate the candidate list or commit resource ownership.

---

## 4. Types and values

### 4.1 The domain boundary

The core must not define an instrument, GPU request, token, exchange order, or concrete financial signal.

Define generic context and candidate parameters. An adapter supplies domain data and typed features. For example:

```ocaml
(* Illustrative domain adapter; not part of the core algebra. *)
type request = {
  id : string;
  enqueue_seq : int64;
  arrival_tick : int64;
  estimate_ticks : int64;
  deadline_tick : int64;
  memory_units : int64;
  priority : int64;
}

type inference_snapshot = {
  version : int64;
  now_tick : int64;
  memory_available : int64;
}
```

An adapter for abstract work orders could instead supply order IDs, received sequence, deadline, cost, and urgency. The same core evaluator must work with both.

Candidate identities must be unique within a set. Define a stable, deterministic ID ordering and reject duplicate IDs at construction. Candidate collections have an explicit initial order; filtering preserves it.

### 4.2 Distinguish output shapes

Use abstract types or phantom-type wrappers to prevent accidental mixing of logically different collections.

| Type | Meaning |
|---|---|
| Candidate_set | Validated collection of distinct candidates |
| Ranked | Ordered collection with known ranking semantics |
| Selection | Subset proposed for action, ordered and distinct |
| Allocation | Chosen candidates plus nonnegative resource consumption and budget accounting |
| Proposal | Typed decision with snapshot version, contract metadata, and diagnostics |
| Abstention | No candidate or a deliberate refusal to decide |
| Eval_error | Invalid/missing input, arithmetic failure, or violated evaluator contract |

Do not represent all of these as unconstrained lists exposed to callers. Use abstract module signatures to protect construction invariants and expose safe inspection functions.

A correctly evaluated empty candidate set or empty legal selection is not an exception. Invalid configuration, duplicate identities, missing required observations, overflow, and execution failure are different conditions.

### 4.3 Data values, identity and units

MVP: checked signed 64-bit integer feature values, Boolean predicates, and opaque string IDs. Use integer ticks for test time, and nonnegative integers for capacity. No floating point in the initial algebra tests. Rank descending without negating integers or subtracting values; use an explicit comparator to avoid overflow.

Represent field/unit metadata explicitly. A scalar score, timestamp, duration, quantity, deadline, bytes, currency amount, and probability should not be treated as interchangeable just because they happen to use integers. The MVP may implement value typing at the GADT level and unit compatibility through constructor validation or adapters; document exactly which guarantees are enforced by the host type system versus checked dynamically. Never claim dimensional types are complete if they are not.

Future extensions: dimensioned scalar types, units and conversions, vectors, interval arithmetic, fixed-point arithmetic, probability distributions, missingness and uncertainty.

---

## 5. Why algebraic data types?

There are two important ways to represent a policy.

### 5.1 Opaque function representation

```ocaml
type ('state, 'input, 'output) opaque_policy =
  'state -> 'input -> 'output
```

Opaque functions are useful for integration, but cannot generally be inspected. A compiler cannot reliably determine which features are read, whether two functions commute, whether they are serializable, or what constraints they preserve.

### 5.2 Symbolic representation

A closed algebraic data type represents the *structure* of a computation.

```ocaml
type direction = Asc | Desc

type predicate_ast =
  | True
  | False
  | Not of predicate_ast
  | And of predicate_ast * predicate_ast
  | Or of predicate_ast * predicate_ast
  (* Other variants represent comparisons of typed expressions. *)
```

Now the system can evaluate, pretty-print, analyze, test, and transform that structure.

A generalized algebraic data type can additionally encode input/output types of composed nodes, so a node accepting a ranked set cannot accidentally receive an unrelated action value.

### 5.3 Proposed GADT shape

The following is illustrative OCaml design notation, **not a claim that this entire snippet has already been compiled**. Refine the public API during implementation; preserve the distinctions and semantics.

```ocaml
type direction = Asc | Desc

(* [('s, 'c, 'a) expr] evaluates to an ['a] for snapshot ['s] and
   candidate ['c]. A typed feature key is interpreted by a domain adapter. *)
type (_, _, _) expr =
  | Int   : int64 -> ('s, 'c, int64) expr
  | Bool  : bool -> ('s, 'c, bool) expr
  | Field : ('s, 'c, 'a) Feature.key -> ('s, 'c, 'a) expr
  | Le    : ('s, 'c, int64) expr * ('s, 'c, int64) expr
            -> ('s, 'c, bool) expr
  | Eq_i  : ('s, 'c, int64) expr * ('s, 'c, int64) expr
            -> ('s, 'c, bool) expr
  | And   : ('s, 'c, bool) expr * ('s, 'c, bool) expr
            -> ('s, 'c, bool) expr
  | Or    : ('s, 'c, bool) expr * ('s, 'c, bool) expr
            -> ('s, 'c, bool) expr
  | Not   : ('s, 'c, bool) expr -> ('s, 'c, bool) expr

type ('s, 'c) rank_key =
  | Key of direction * ('s, 'c, int64) expr

(* Candidate_set.t, Ranked.t, Selection.t and Allocation.t
   are abstract types supplied by their respective modules. *)
type (_, _, _) policy =
  | Id : ('s, 'a, 'a) policy

  | Then : ('s, 'a, 'b) policy * ('s, 'b, 'c) policy
           -> ('s, 'a, 'c) policy

  | Filter : ('s, 'c, bool) expr
             -> ('s, 'c Candidate_set.t, 'c Candidate_set.t) policy

  | Rank : ('s, 'c) rank_key list
           -> ('s, 'c Candidate_set.t, 'c Ranked.t) policy

  | Take : int
           -> ('s, 'c Ranked.t, 'c Selection.t) policy

  | Greedy_pack : ('s, 'c, int64) expr * int64
                  -> ('s, 'c Ranked.t, 'c Allocation.t) policy
```

A public smart constructor should validate quantities such as a nonnegative take count or capacity. Consider making the raw constructors private or internal. An interpreter needs an explicit context containing the snapshot, typed feature resolver, and identity semantics. For GADT recursive interpreters use locally abstract types where needed.

The GADT guarantees **shape compatibility**, not that an arbitrary composed policy is economically useful, mathematically optimal, safe to execute in the current world, or dimensionally valid. Those properties need separate contracts, analyses and validation.

### 5.4 Typed features, explicit registry

Model features as typed keys identified by namespace and stable name, together with value/unit descriptors. The registry resolves a key for a given snapshot and candidate.

An initial adapter may use typed getters internally. Keep arbitrary functions outside the rewriteable symbolic core; the core observes them through a declared feature contract and explicit errors. Do not rely on comparing closures or serializing them. Feature keys and types, rather than closure identity, should eventually be represented in a portable IR.

Implementation options: a domain-specific GADT providing feature witnesses; an extensible typed key registry; or a simpler closed prototype with typed adapters. Pick the smallest design that demonstrably supports at least two different domains. Record the choice. Avoid unsafe casts such as Obj.magic.

### 5.5 Two layers of composition

1. **Expression algebra:** arithmetic, comparisons, tests and Boolean conditions.
2. **Decision algebra:** filtering, ranking, selection, allocation and higher-order composition.

Eventually there may be an action algebra for typed external proposals, a temporal algebra for state and delayed feedback, and adaptation operators over policy graphs. Keep these layers distinct rather than forcing every operation into one huge recursive enum.

---

## 6. Primitive taxonomy and semantics

Build a small implementation first, but maintain a taxonomy as the research vocabulary expands. The following catalog is an intended design inventory, **not an instruction to implement every primitive immediately**.

### 6.1 Observation and feature primitives

| Primitive | Meaning | Stage |
|---|---|---|
| Constant | Literal typed value | MVP |
| Field | Read named typed candidate/snapshot feature | MVP |
| Enqueue sequence | Ordinal identity from an ordered queue | MVP adapter |
| Arrival time | Time observation, not automatically queue order | MVP adapter |
| Estimated duration | Estimated total processing time | MVP adapter |
| Deadline | Absolute deadline in a declared clock | MVP adapter |
| Priority | Domain-provided ordinal or score | MVP adapter |
| Resource demand | Candidate's nonnegative consumption | MVP adapter |
| Available resource | Snapshot resource bound | MVP adapter |
| Waiting time | Current time minus arrival | Next |
| Remaining work | Estimated unfinished work | Next |
| Slack | Deadline minus current time minus remaining work | Next |
| Age | Elapsed time since reference event | Next |
| Windowed observations | Rolling statistics over event-time data | Later |
| Belief / uncertainty | Distribution or bounds on latent state | Later |
| Derived domain features | External typed estimators with contracts | Later |

### 6.2 Predicate and expression primitives

| Family | Candidate operations | Stage |
|---|---|---|
| Boolean | true, false, not, and, or | MVP |
| Integer comparison | less, less-or-equal, equal, greater, greater-or-equal | MVP (derived constructors allowed) |
| Eligibility | valid, admitted, available, nonexpired | Use comparison/predicate composition |
| Threshold | above, below, in_range | MVP derived |
| Numeric | checked add/subtract, min/max, abs, multiply | Next, with overflow semantics |
| Arithmetic ratios | divide, normalize, weighted sum | Later, specify precision and division by zero |
| Set/mask predicates | membership, intersection, eligibility mask | Next |
| Confidence | threshold a calibrated confidence feature | Later |

Do not silently interpret missing values as zero, false, or infinite priority. Define the initial semantics for required fields as explicit errors. Any later default or tri-state logic must be an explicit node.

### 6.3 Ranking primitives and named policies

| Reusable primitive | Typical expression | Named policy or application |
|---|---|---|
| Ascending key | Asc(arrival_sequence) | FIFO |
| Descending key | Desc(arrival_sequence) | LIFO |
| Ascending key | Asc(estimated_duration) | SJF |
| Ascending key | Asc(remaining_work) | SRPT candidate selection; preemption needs extra mechanism |
| Ascending key | Asc(deadline) | EDF |
| Descending key | Desc(priority) | Priority scheduling |
| Descending key | Desc(waiting_time) | Oldest waiting candidate |
| Ascending key | Asc(slack) | Least laxity / least slack |
| Ascending key | Asc(cost) | Minimum-cost candidate |
| Descending key | Desc(benefit) | Highest-value candidate |
| Lexicographic | Desc(priority), Asc(enqueue_sequence) | Priority with FIFO ties |
| Lexicographic | Asc(deadline), Asc(estimate) | Deadline-first with SJF tie rule |
| Weighted score | Weighted typed features | Multi-attribute ranking (later) |
| Pareto ordering | Dominance across objectives | Partial-order selection (later) |
| Randomized ranking | Seeded random ordering | Later; requires explicit randomness |

All ranking operations in MVP must produce a **total deterministic order** on valid inputs. Evaluate ordered keys lexicographically; use stable candidate ID ascending as the final mandatory tie-break. A named policy can explicitly specify additional keys before the final ID. Document that equal scores do not imply equal candidates.

For future Pareto methods, distinguish a partial order from a total order; do not just use an inconsistent comparator in a sorting function.

Ranking is not selection. A ranked vector contains every eligible candidate; selecting its prefix may propose only a subset.

### 6.4 Selection primitives

| Operation | Input → output | Stage |
|---|---|---|
| Filter | Candidate set → candidate set | MVP |
| Rank | Candidate set → ranked collection | MVP |
| Take(k) | Ranked collection → ordered selection | MVP |
| First / top-1 | Alias for Take(1) | MVP |
| Top-k | Alias for Take(k), k ≥ 0 | MVP |
| Reject-all | Constant empty selection with reason | Next |
| Argmin / argmax | Rank + take reference semantics | MVP derived |
| Partition | Candidate set → accepted and rejected sets | Next |
| Sample | Candidate set → randomized selection | Later |
| Pareto frontier | Candidate set → nondominated set | Later |
| Constrained best | Feasible candidates → maximal/minimal element | MVP via filter/rank/take |

The interpreter may initially sort the entire set. Replacing full sort with a linear-time minimum scan is an optimization only if tie-breaking, errors, selected result, and the chosen observable semantics are preserved.

### 6.5 Feasibility and allocation primitives

| Operation | Meaning | Stage |
|---|---|---|
| Individual eligibility | Candidate satisfies a predicate | MVP |
| Capacity check | Cost of candidate ≤ available budget | MVP derived |
| Greedy pack | Traverse ranked list, accepting a nonnegative cost when it fits residual capacity; skip others | MVP |
| Aggregate feasibility | Sum selected costs ≤ budget | MVP verifier |
| Guard | Reject or abstain when a declared constraint fails | Next explicit general operator |
| Budget partition | Split global capacity into quotas | Next |
| Reservation | Atomically reserve shared resources before commit | Future runtime |
| Multi-resource capacity | Vector of nonnegative costs bounded componentwise | Later |
| Knapsack | Optimize utility under discrete constraints | Later, exact or heuristic named explicitly |
| General constraint solver | Define feasible combinations and optimize objective | Later |
| Robust feasibility | Check constraints across scenarios/uncertainty sets | Research |

A collection of individually feasible candidates is not necessarily jointly feasible. Greedy packing is a deterministic heuristic, not a promise of maximal utility, maximal filled capacity, or maximal cardinality.

### 6.6 Composition operators

| Operator | Semantics | Stage |
|---|---|---|
| Id | Return input unchanged | MVP |
| Then | Evaluate left, feed result into right, fail explicitly on errors | MVP |
| Conditional | Select one branch based on a defined context predicate | Next |
| Product | Compute pair of outputs from common input and snapshot | Next, sequential reference execution |
| Merge | Explicitly combine outputs under a declared conflict rule | Later |
| Override | Prefer higher precedence on specified outcomes | Later |
| Fallback | Evaluate alternative only on specified statuses | Later |
| Guard | Check or restrict decision, with explicit rejection semantics | Next |
| Allocate | Combine decisions under shared resource constraints | Later general operator |
| Feedback | Use delayed state/results in next epoch | Later |
| Configure | Apply a validated parameter update | Later |
| Select_policy | Choose a policy using a meta-policy | Later |
| Synthesize | Search a restricted typed grammar under constraints | Research |

A parallel product is not permission to cause simultaneous external effects. For MVP the semantics are pure. Concurrency, effects and transactional commit are separate concerns.

---

## 7. Core semantics and edge cases

Write the semantic specification before implementing optimizations.

### 7.1 Filter

Given a distinct candidate sequence X and a predicate p evaluated with a fixed immutable snapshot, return the subsequence of candidates satisfying p, preserving input order.

A candidate with a missing required feature should cause an explicit evaluation error in MVP. For reproducible error handling, define evaluation order (left-to-right candidate traversal; left-to-right expression evaluation with specified short-circuiting). The semantics of error reporting and trace are distinct from equivalence of successful decisions.

### 7.2 Rank

Evaluate ranking features once per candidate for the reference interpreter, using a specified traversal order; then compare cached keys. Rank comparisons must be deterministic and overflow-safe. No repeated comparator-side effects. A zero-key ranking is either rejected by a smart constructor or explicitly defined as stable ID order; choose one and document it (recommend defining it as ID order for a useful identity-free total order).

### 7.3 Take

Take up to k elements in ranking order. k must be nonnegative. k = 0 yields an empty selection; k beyond input length yields every ranked candidate. Selection is ordered; its membership has no duplicates.

### 7.4 Greedy pack

Given ranked candidates R, budget B ≥ 0 and nonnegative cost c(x), scan in rank order:

```text
remaining := B
selected  := []
for candidate in R:
    demand := evaluated cost(candidate)
    if demand < 0: return InvalidCost
    if demand <= remaining:
        append candidate to selected
        remaining := remaining - demand
    else:
        skip candidate
return Allocation(selected, used = B - remaining, remaining)
```

A cost of zero is allowed. All cost expressions must be checked, even for candidates that would not fit. Validate the nonnegative inputs and checked arithmetic. Do not truncate the ranked list before the scan, since that changes the policy. Record skip reasons. The invariant is 0 ≤ used ≤ budget, used + remaining = budget, and the selected set is a distinct subsequence of ranked input.

### 7.5 No feasible candidate, invalid configuration and failures

The public API must distinguish at least:

- Successful empty selection or allocation.
- Successful nonempty proposal.
- Invalid input/configuration/evaluation (typed error).
- Later explicit abstention, rejection, timeout, or stale-snapshot status.

In MVP a pure selection can be empty without any error; an application adapter may translate that into an abstention. Do not implement automatic fallback on an empty result unless the composition explicitly requests it.

### 7.6 Propose, validate, commit

Only propose in the core. A future integration must validate snapshot version/freshness and resource availability against authoritative current state, then reserve and commit atomically as required by its domain. The core owning a mathematical snapshot does not mean it owns the actual device resource, portfolio, queue, or external order.

```text
domain snapshot(version=v) → evaluate → proposal(v)
                                      ↓
                              current-state checks
                                      ↓
                              reserve/commit or retry
```

---

## 8. Composition laws and feasibility

### 8.1 Define observational equivalence

For a specified class of valid inputs, P ≡ Q when the two produce the same declared observable output.

Several increasingly strong definitions may be studied: equal candidate IDs and order, equal allocations, equal failure outcomes, equal traces, equal probability distributions, equal externally committed effects. The MVP primarily tests successful decision outputs; it does **not** claim that changes in diagnostics, execution costs, or failures are invisible in every context.

Diagnostic traces must say which policy variant executed. An optional optimized graph need not have the same internal trace as the original, but must maintain the promised observable contract.

### 8.2 Candidate laws for pure, total semantics

Using pipeline notation P >> Q = evaluate P then Q:

| Law | Condition |
|---|---|
| Id >> P ≡ P and P >> Id ≡ P | Type compatibility; same snapshot and observation contract |
| (P >> Q) >> R ≡ P >> (Q >> R) | Well-typed pure composition; interpreter error/effect semantics consistent |
| Filter(True) ≡ Id | Candidate-set shape, no diagnostic distinction promised |
| Filter(False) returns empty | Valid set; total pure predicates |
| Filter(p) >> Filter(q) ≡ Filter(p ∧ q) | Total pure predicates on fixed snapshot and immutable candidate attributes |
| Filter(p) >> Filter(q) ≡ Filter(q) >> Filter(p) | Same conditions; compare successful candidate outputs |
| Filter(p) >> Filter(p) ≡ Filter(p) | Same conditions including unchanged state |
| Rank(keys) >> Take(1) ≡ Best(keys) | Same total ranking order, tie-break and declared failures |
| Rank(keys) >> Take(k) ≡ TopK(keys,k) | Same order and selected prefix when optimized algorithm is used |

Treat these as explicit testable/provable law schemas. Do not apply filter commutation simply because both nodes are named Filter: reordering fallible or time-dependent predicates could change their error or diagnostic behavior. An eventual rewrite system must know when its side conditions hold.

Do not define policy equality as comparing serialized AST text. Structural equality is one cheap check, not semantic equivalence. Full equivalence for arbitrary opaque functions is not a realistic first goal.

### 8.3 Non-laws and counterexamples

**Filtering after taking one vs filtering before selecting**: if the highest-scoring candidate is infeasible, selecting it first then rejecting produces no chosen candidate, while filtering first can choose another legitimate one. These are different constructions. Typed shapes should require an explicit adapter/operator to filter an already selected collection.

**Allocation order matters**: sequential policies consume a shared budget and observe different residual capacity. Independently choosing each candidate from the full budget can violate a global invariant.

**A guard need not preserve utility**: guarding a selected proposal can reject it without finding the next-best feasible proposal. A constrained optimizer operates on the feasible search space instead.

**Ranking reversal or score weighting can change the objective**: not every transformation that reduces compute preserves chosen behavior.

### 8.4 Feasibility contracts

For an input candidate set C and selected set A:

```math
A \subseteq C
```

If per-candidate predicate f is mandatory:

```math
\forall a \in A,\ f(s,a)=\mathrm{true}
```

For one resource budget:

```math
\sum_{a \in A} c(s,a) \leq B(s),\qquad c(s,a)\geq 0
```

Candidate feasibility, joint feasibility, temporal feasibility (still valid when committed), and optimality are different guarantees.

For independent policy components with assigned disjoint budgets b_i and usages a_i, show that if each guarantees 0 ≤ a_i ≤ b_i and sum(b_i) ≤ B, then sum(a_i) ≤ B. This small compositional theorem should be documented and tested; techniques for overlapping and changing resource sets are later research.

### 8.5 Contract metadata and effect analysis

Eventually each primitive/composition should carry machine-readable facts:

- input/output type and units;
- required fields and read set;
- assumptions/preconditions;
- output guarantees and resource bounds;
- purity, totality, determinism, timing and failure modes;
- mandatory checks and provenance;
- read/write effect sets for future stateful policies;
- declared semantic equivalence relation for rewrites;
- backend capability and numerical precision;
- allowed parameter bounds and replacement contracts.

For MVP derive required features and basic structural properties by walking the AST; do not build an elaborate effect system or prove what depends on arbitrary domain getters. Tag unknown properties explicitly. Use a pure/total feature adapter contract for test cases where filter laws are evaluated.

---

## 9. Programmer-facing composition syntax

Offer low-ceremony smart constructors and combinators. Syntax below is illustrative; implementation may refine names and signatures while retaining behavior.

```ocaml
(* Generic names: features are supplied by an adapter. *)
let fifo ~sequence =
  rank [asc sequence] >>> take 1

let sjf ~duration ~sequence =
  rank [asc duration; asc sequence] >>> take 1

let edf ~deadline ~sequence =
  rank [asc deadline; asc sequence] >>> take 1

let priority ~priority_key ~sequence =
  rank [desc priority_key; asc sequence] >>> take 1

let feasible_priority ~cost ~budget ~priority_key ~sequence =
  filter (le cost budget)
  >>> rank [desc priority_key; asc sequence]
  >>> take 1
```

These are constructors of symbolic policies; they must not evaluate data at construction time. The operator >>> is left-to-right pipeline composition. Rank outputs a Ranked collection and Take consumes one.

If budget is a snapshot expression rather than a literal, encode its value through a typed feature with no candidate dependence, or introduce a separately typed context expression. Evaluate a shared budget consistently from the snapshot. Do not secretly recalculate it from each candidate or permit a candidate-dependent global capacity.

A named greedy allocation policy can reuse the same ordering:

```ocaml
let pack_priority ~priority_key ~sequence ~cost ~budget =
  rank [desc priority_key; asc sequence]
  >>> greedy_pack ~cost ~budget
```

The MVP may use an integer literal for the greedily packed budget as shown in the GADT, constructed from a validated immutable snapshot by the caller. A later IR can make context-only parameters first-class.

The same primitives should express variants without changing core source. A new named policy is generally a builder over existing primitives; only add a primitive when the semantic vocabulary genuinely lacks an operation.

---

## 10. Concrete acceptance examples

### 10.1 Example: a scheduling workload

Use this fixture (time and memory in synthetic consistent integer units):

| ID | Enqueue sequence | Arrival | Estimated duration | Deadline | Priority | Memory cost |
|---|---:|---:|---:|---:|---:|---:|
| A | 1 | 10 | 7 | 30 | 9 | 8 |
| B | 2 | 10 | 3 | 25 | 3 | 3 |
| C | 3 | 12 | 3 | 20 | 8 | 2 |
| D | 4 | 13 | 10 | 40 | 5 | 6 |

Snapshot: version 42; now = 15; available memory = 5.

Expected results:

| Expression | Expected ordered IDs / output |
|---|---|
| FIFO | A |
| LIFO | D |
| SJF, then queue sequence | B |
| EDF | C |
| Highest priority | A |
| Filter(memory ≤ 5) | B, C in original sequence order |
| Filter(memory ≤ 5) >> FIFO | B |
| Filter(memory ≤ 5) >> highest priority | C |
| Filter(priority ≥ 5) >> Filter(memory ≤ 5) | C |
| Filter(memory ≤ 5) >> Filter(priority ≥ 5) | C |
| Rank priority descending >> Take(2) | A, C |
| Rank priority descending >> Greedy_pack(memory,5) | C, B; used 5, remaining 0 |
| Rank FIFO ascending >> Greedy_pack(memory,5) | B, C; used 5, remaining 0 |

For the last two packing cases, A is skipped because cost 8 cannot fit. Ranking priority desc scans A, C, D, B, therefore selected C then B. Ranking FIFO scans A, B, C, D. These are different ordered proposals even when their membership and consumption agree.

Add empty set, all infeasible, zero-cost candidate, and exact-fit cases. Test candidates with identical timestamps but distinct enqueue sequences and with equal score keys but unique IDs.

### 10.2 Example: domain-independent work allocation

Define an adapter for abstract jobs with fields: id, insertion sequence, expected completion duration, deadline, cost, and urgency. Make jobs whose cost coincides with A–D memory above and reuse exactly the same generalized ranking and capacity primitives.

Demonstrate that changing from an inference request's memory cost to an abstract job's monetary-unit cost changes the adapter and values, not the core library. Use synthetic values, not real orders or investment recommendations.

Optional third adapter: simulated trade-order or warehouse dispatch proposals. Treat pricing, economic forecasting, position-sizing, and real execution as domain-specific. No exchange or brokerage calls.

### 10.3 Example: incompatible typing

The following conceptual expression should be impossible through the typed public combinators, or explicitly rejected at graph validation:

```text
Take(1) >> Rank(...)
```

A Take consumes ranked candidates and returns a selection. Rank expects a candidate set. A caller wishing to re-rank a selection must perform an explicit, semantically defined conversion.

Also reject a Boolean expression used as an integer rank key, negative count/capacity, duplicate candidate IDs, and mismatched required feature/unit metadata.

---

## 11. Repository structure

Start with a compact, navigable repository. Layers should remain independently testable; splitting them into separate packages is optional initially.

```text
policy-algebra/
├── README.md
├── LICENSE                       # Choose only with owner approval or use existing license
├── dune-project
├── policy_algebra.opam
├── lib/
│   ├── dune
│   ├── value.ml/.mli             # Explicit value and numeric semantics
│   ├── feature.ml/.mli           # Typed feature keys/resolution
│   ├── candidate_set.ml/.mli
│   ├── ranked.ml/.mli
│   ├── selection.ml/.mli
│   ├── allocation.ml/.mli
│   ├── expr.ml/.mli              # Typed expression ADT/GADT
│   ├── policy.ml/.mli            # Typed policy AST and public combinators
│   ├── error.ml/.mli
│   ├── contract.ml/.mli
│   ├── eval.ml/.mli              # Pure reference interpreter
│   ├── inspect.ml/.mli           # Pretty printer, required fields, structure
│   └── named.ml/.mli             # FIFO, SJF, EDF, priority builders
├── examples/
│   ├── dune
│   ├── inference_requests.ml
│   └── work_allocation.ml
├── test/
│   ├── dune
│   ├── fixtures.ml
│   ├── primitive_tests.ml
│   ├── composition_tests.ml
│   ├── feasibility_tests.ml
│   ├── law_properties.ml
│   └── counterexamples.ml
├── docs/
│   ├── semantics.md
│   ├── primitive-catalog.md
│   ├── algebra-laws.md
│   ├── feasibility.md
│   ├── extension-guide.md
│   └── adr/
│       ├── 0001-ocaml-reference.md
│       ├── 0002-typed-ast.md
│       └── 0003-snapshot-and-errors.md
└── future/                       # Design notes only until approved
    ├── ir.md
    ├── optimizer.md
    └── backends.md
```

This tree is the MVP layout. A possible long-term layout for the broader taxonomy is sketched in Section 15.9; do not create it during the MVP.

If the agent chooses fewer files for the initial implementation, preserve module boundaries and public documentation. Do not create empty modules merely to imitate the tree. Use interfaces for invariants and an intentionally small public API.

### Rules of dependency

- Scalar values, features and collection invariants cannot depend on particular example domains.
- Expressions depend on typed features/values.
- Policies depend on expressions and collection shapes.
- Interpreter depends on policy structure, not the example application.
- Inspectors and future optimizer consume the symbolic form.
- Domain adapters use the public core.
- No core imports from an example, Ola-RT, OLOWO or hardware backend.

---

## 12. Verification and testing strategy

### 12.1 Example-based tests

Every primitive gets a small table of input, expected output, and edge cases. Test the acceptance workload exactly and ensure output order is correct. Include zero-capacity, zero-cost, empty, missing feature, negative cost, extremely large 64-bit values, ties, invalid parameters and duplicate identity fixtures.

### 12.2 Property-based tests

Generate bounded random candidate sets with unique IDs and valid integer values. Record reproducible seeds for any failing input.

Recommended initial properties:

1. **Subset:** every selected candidate occurs in the input set.
2. **Uniqueness:** every selected ID occurs at most once.
3. **Filter order:** filtered sequence is a subsequence of the input.
4. **Filter truth:** every retained element satisfies the predicate.
5. **Filter commutation:** for separately generated total pure predicates on fixed immutable data, swapping two filters preserves the retained ordered sequence.
6. **Filter fusion:** sequential filters match conjunction under the same side conditions.
7. **Ranking order:** rank keys are lexicographically ordered with tie-break semantics.
8. **Ranking completeness:** Rank returns exactly the original candidate identities.
9. **Deterministic ties:** changes in input permutation do not alter Rank results when keys plus ID define a total order.
10. **Take size:** length = min(k,n) for valid rank input and k ≥ 0.
11. **Top-1 maximality/minimality:** no remaining input element ranks before the selected element.
12. **Packing safety:** used and remaining are nonnegative, used ≤ budget, used + remaining = budget.
13. **Packing consistency:** selected amounts sum to used and selected identities are a subsequence of the ranked input.
14. **Composition identity/associativity:** generated well-typed pure successful pipelines obey the laws.
15. **Replay determinism:** repeated evaluation of same policy, snapshot and input has the same semantic output.
16. **Cross-domain reuse:** a domain adapter mapping identical abstract features to distinct record types yields equivalent abstract decisions.
17. **Counterexamples:** assert that known unsafe transformations do not compare equivalent, including select-before-guard and shared-budget independent allocation.

An empirical property test does not prove a law. Add proof sketches for the restricted algebra in docs/algebra-laws.md and annotate conditions. Future formal verification might use a proof assistant or bounded model checker; that is outside the first release.

### 12.3 Diagnostics

Return typed errors without uncaught exceptions on expected invalid inputs. Preserve explicit node and feature names. For small examples, output a readable trace:

```text
snapshot_version: 42
policy: filter(cost <= 5) >> rank(priority desc) >> take(1)
filter: A rejected; B accepted; C accepted; D rejected
rank: C, B
take: C
proposal: C
```

Trace format may be internal initially; do not make law tests depend accidentally on implementation-specific diagnostic order. Distinguish a semantic decision result from a diagnostic trace.

---

## 13. Policy IR and optimizer direction (after MVP)

The typed DSL is convenient for safe OCaml construction. A portable IR must instead be explicit about types, feature references, units, operators and semantic version, and must be validated before execution.

An example future representation (illustrative only):

```json
{
  "schema_version": 1,
  "input_shape": "candidate_set",
  "pipeline": [
    { "op": "filter", "predicate": {
        "op": "le", "lhs": { "feature": "resource_demand", "type": "i64", "unit": "resource_unit" },
        "rhs": { "context": "capacity", "type": "i64", "unit": "resource_unit" }
    }},
    { "op": "rank", "keys": [
        { "feature": "priority", "direction": "desc" },
        { "feature": "enqueue_sequence", "direction": "asc" }
    ], "tie_break": "id_asc" },
    { "op": "take", "count": 1 }
  ],
  "output_shape": "selection"
}
```

Never deserialize arbitrary callbacks or unsafe executable code. Validate dynamic input into a typed representation (potentially using existential packages for unknown output types). Define versioning, canonical serialization, feature resolution, partial failure and cross-backend semantics before treating this as a stable ABI.

### Optimization opportunities

| Transformation | Preconditions / validation |
|---|---|
| Identity elimination | Typed identity, preserved observable behavior |
| Filter fusion | Pure total predicates, unchanged context, error/trace policy understood |
| Reorder filters | Same successful semantics and explicit cost model |
| Constant folding | Exact checked semantics, no suppressed errors |
| Common feature extraction | Identical feature identity/params/snapshot, pure contract |
| Dead-branch elimination | Predicate proven constant, no effects discarded |
| Rank + Take(1) → Best | Exact same total order/tie-break and declared errors |
| Rank + Take(k) → TopK | Exact same ordered prefix |
| Constraint fusion | Same logical constraints and missing-data behavior |
| Incremental reevaluation | Dependencies and temporal validity explicit |

Measure optimized vs reference execution across candidate sizes. Count feature reads, allocations, wall-time latency and output parity. Do not equate fewer nodes with better performance.

The long-term IR may become a graph instead of a linear pipeline. Effects, state ownership, clocks and resource constraints must then be first-class. Avoid unrestricted instantaneous feedback cycles.

---

## 14. Runtime and hardware boundary

The project should grow in this order:

```text
Symbolic policies → Reference interpreter → Typed analysis
                 → Safe optimization → Versioned Policy IR
                 → Runtime integration → Hardware lowering
```

The generic policy algebra describes **what** decision computation is intended. The runtime manages **when** it is evaluated, against **which snapshot**, on **which device**, and how proposals are validated and committed. A processor executes selected numerical and logic operations.

| Layer | Responsibilities |
|---|---|
| Algebra | Types, operators, laws, feasible composition |
| Compiler | Type/contract validation, analysis, transformation, lowering |
| Domain adapter | Meaning, observations, features, resource semantics |
| Reference interpreter | Executable mathematical baseline |
| Runtime | State ownership, scheduling, cancellation, versioned updates, commit |
| Accelerator | Fast supported computations with numerical/timing contract |

Potential Hardcaml kernels: per-candidate comparisons, eligibility-mask conjunction, comparator trees for argmin/argmax, stable key comparisons, top-k networks, checked budget counters, and weighted reductions. Not every policy should execute on an FPGA; evaluate measured transfer overhead, throughput, latency, precision and hardware resource cost.

For an exact integer subset, a future hardware implementation should match the reference interpreter's feasible IDs, ordering, ties and resource accounting. For approximate numerical backends define a new explicit contract, e.g. certified score error plus adequate score separation, rather than assuming exact parity.

Do not implement HDL or a custom ISA during the MVP.

### Deriving functional units from policy evidence

If the algebra eventually covers many of the families in Section 15, the policy graphs themselves become evidence for which operations recur. A decision-oriented processor should be designed from that evidence (operation frequency, data widths, latency sensitivity, transfer cost), not from speculation. Candidate functional units, to be confirmed or rejected by measurement:

| Hypothetical functional unit | Accelerated operation |
|---|---|
| Predicate engine | Eligibility and authorization checks; mask conjunction |
| Selection engine | Argmin, argmax, top-k, lexicographic comparison |
| Constraint engine | Feasibility verification |
| Resource engine | Checked budget accounting |
| Graph engine | Routing and placement computations |
| Statistical engine | Estimation and belief updates |
| Temporal unit | Timers, counters, deadlines, windows |
| Vector arithmetic unit | Scoring, control and optimization arithmetic |

---

## 15. Generality benchmark: a taxonomy of decision policies

This section is a long-term research instrument, not an implementation task for the MVP. It names the families of decisions the algebra should eventually be able to *represent*, so that progress on the generality question (Section 1) can be measured.

### 15.1 Principle: represent, do not reduce

The framework should be able to represent every family below, but they must not all be forced into one decision primitive. Some are selection problems; others are allocation problems, stateful controllers, temporal rules, authorization decisions or distributed coordination mechanisms. Identifying those differences precisely is part of the research.

Conversely, a family name describes what a decision *means*, not necessarily a distinct computation. LRU eviction and FIFO dispatch may share exactly the same ranking-and-selection structure while their outputs mean "remove this" versus "run this". For each family, the research question is: **which genuinely new primitives, types or operators does it require, and which parts are reinterpretations of existing ones?** Adding a primitive must be justified by a missing semantic operation (Section 9), not by a new application name.

Organize the core library around the mathematical structure of decisions, not around application domains. Domain-specific meaning stays in adapters and examples.

### 15.2 Decision families

| Family | Decides | Example | Plausible output type | MVP coverage |
|---|---|---|---|---|
| Selection | Which candidate to choose | FIFO, LRU victim | Selection | Yes |
| Ranking | How to order candidates | Priority scheduling | Ranked | Yes |
| Admission | Whether something is permitted to enter | Rate limiting | Admit / reject with reason | Partly (filter; no counters or clock) |
| Allocation | How much to assign | Fair share, greedy pack | Allocation | Single-resource greedy only |
| Placement | Where something should execute | Load balancing, bin packing | Candidate → destination assignment | No |
| Replacement | What to remove | Cache eviction | Selection interpreted as victims | Stateless part only |
| Routing | Which path to follow | Shortest path | Path over a graph | No |
| Timing | When something should happen | Retry backoff | Scheduled time or delay | No |
| Control | How to adjust a system | PID controller | Actuation value plus state update | No |
| Authorization | Whether an action is allowed | RBAC, ABAC | Permit / Deny / Not_applicable / Indeterminate | No |
| Coordination | How multiple entities act together | Quorum decisions | Joint decision or member set | No |
| Adaptation | How other policies should change | Regime-based switching | Validated policy or configuration update | No |

"Plausible output type" is a starting hypothesis to be refined, not a committed API.

### 15.3 Computational classes

Separate the *structure* of a decision (15.2) from its *computational class*. The classes are orthogonal properties, not mutually exclusive categories: a policy may be simultaneously stochastic, stateful, temporal and distributed. Contracts (Section 8.5) should make each property explicit.

| Class | Signature (sketch) | Examples |
|---|---|---|
| Stateless deterministic | P : S → A | Ranking, filtering, thresholds (the MVP) |
| Stateful | P : S × M → A × M | Round robin, retries, PID, usage counters |
| Stochastic | P : S → 𝒫(A) | Random selection, exploration, sampling |
| Temporal | Depends on clocks, history and future actions | Timeouts, backoff, deadlines, windows |
| Distributed | Multiple deciders with possibly inconsistent observations | Replication, distributed scheduling, quorums |

These refine the general form in Section 3.3. In the reference semantics, stochastic policies receive randomness explicitly (ξ) so that evaluation stays reproducible; the distribution 𝒫(A) is the semantic object, a seeded sample is an execution.

### 15.4 Benchmark catalogue: resource management

| Policy | Candidate composition | Additional requirements |
|---|---|---|
| FIFO | Rank by enqueue sequence, take first | Queue state |
| Round robin | Select next candidate cyclically | Persistent cursor (stateful) |
| SJF | Rank by estimated duration, take first | Duration estimates |
| LRU | Rank by oldest access, take victim | Access history |
| LFU | Rank by lowest access count, take victim | Frequency counters |
| Best fit | Filter feasible resources, rank by unused capacity | Capacity state; checked subtraction |
| Fair share | Allocate under fairness constraints | Usage history |
| Rate limiting | Check remaining budget, admit or reject | Clock and counters |
| Load balancing | Rank destinations by load, take first | Distributed observations |
| Consistent hashing | Map key to eligible destination | Hash-ring membership; deterministic hash |
| Autoscaling | Evaluate load, determine desired capacity | Feedback and switching cost |
| Power management | Trade performance against energy | Hardware state |

FIFO, SJF, LRU and LFU share one ordering primitive, Rank(Asc(f)), differing only in the feature f supplied by the domain:

```ocaml
(* Illustrative; final tie-break by candidate ID is implicit (Section 6.3). *)
let fifo = rank [asc enqueue_sequence] >>> take 1
let sjf  = rank [asc duration]         >>> take 1
let lru  = rank [asc last_access]      >>> take 1
let lfu  = rank [asc access_count]     >>> take 1
```

The adapter supplies the observations and decides whether the selected candidate is dispatched or evicted. Note what this does *not* capture: maintaining access history, and behaviours such as write-back caching (dirty state, persistence, asynchronous effects), need state and effect primitives that an ordering primitive alone cannot express.

Similar reuse tests worth running: rendezvous (highest-random-weight) hashing is rank-descending-by-hash(key, destination) then take 1, provided the hash is a declared deterministic feature; best fit is filter-then-rank over a derived feature requiring checked subtraction (a "Next" numeric primitive in Section 6.2).

### 15.5 Benchmark catalogue: networking and reliability

These introduce graph-based decisions, temporal behaviour and distributed state.

| Policy | Required abstractions |
|---|---|
| Shortest-path routing | Graph traversal, cost minimization |
| BGP route selection | Eligibility filtering, lexicographic ranking |
| Congestion control | Feedback, state estimation, parameter adjustment |
| Traffic shaping | Budgets, temporal constraints, admission |
| Failover | Failure detection, fallback, destination selection |
| Retry with backoff | Stateful transitions, timers, bounded retries |
| Quorum selection | Set cardinality, membership and availability constraints |
| Replica placement | Constrained allocation, topology awareness |

A retry policy determines a *future action using remembered state and time*, rather than selecting a candidate:

```text
if failure_is_retryable:
    if attempts < max_attempts:
        schedule_retry(backoff(attempts))
    else:
        return failure
else:
    return failure
```

This suggests a family of temporal primitives: delay, deadline, timeout, retry, cooldown, rate limit, event window and periodic evaluation (see also Section 16.2).

### 15.6 Benchmark catalogue: authorization and conflict resolution

Security policies introduce permission, obligation and prohibition. An authorization decision is four-valued rather than Boolean:

```ocaml
(* Illustrative. *)
type authorization_decision =
  | Permit
  | Deny
  | Not_applicable
  | Indeterminate of error
```

For example, P = P_role ∧ P_network permits only a user who holds the required role *and* satisfies network restrictions; failing either yields Deny.

Rules compose through explicit conflict-resolution operators:

| Operator | Meaning |
|---|---|
| Deny overrides | Any denial takes precedence |
| Permit overrides | A permit takes precedence, under specified semantics |
| First applicable | Use the first matching rule |
| All required | Every mandatory condition must pass |
| Obligations | Permit only with associated required actions |
| Escalation | Require additional approval |

These operators are well-established prior art (for example XACML's rule- and policy-combining algorithms, and policy languages such as Cedar); study them before claiming anything new. Their interest here is that they may generalize beyond security: a mandatory resource-safety constraint in Ola-RT overriding a scheduling recommendation has the same shape as a prohibition overriding a permission. This relates to the Override, Fallback and Guard operators in Section 6.6.

### 15.7 Benchmark catalogue: learning and control

These matter most for the adaptive processor.

| Policy | Mathematical foundations |
|---|---|
| PID | Feedback, integration, differentiation |
| Model predictive control | Constrained sequential optimization |
| Epsilon-greedy | Randomized conditional selection |
| Multi-armed bandits | Exploration, expected-reward estimation |
| Reinforcement learning | State, action, reward, policy optimization |
| Bayesian decision policy | Belief updates, expected utility |
| Robust control | Optimization under model uncertainty |

PID:

```math
u_t = K_p e_t + K_i I_t + K_d D_t
```

decomposes into error measurement, integral state, derivative estimation, weighted arithmetic, aggregation and optional output saturation; each can be a separate operation. It also requires non-integer arithmetic, so it depends on the fixed-point or precision work listed in Section 4.3.

Epsilon-greedy is a conditional composition over explicit randomness:

```math
\pi_\epsilon(s) =
\begin{cases}
\mathrm{RandomAction}(s) & \text{with probability } \epsilon \\
\arg\max_a Q(s,a) & \text{otherwise}
\end{cases}
```

The framework should admit learned models as typed, contract-bearing feature or policy components without requiring every policy to involve machine learning.

### 15.8 Boundaries of the algebra

The algebra governs decisions; it does not replace the mechanisms that establish system guarantees.

- **Consistency models.** Strong and eventual consistency are guarantees of a distributed protocol, not individual decision algorithms. The algebra may describe quorum choices, replica placement and retry behaviour; the protocol must actually establish the advertised guarantee.
- **Authentication.** Cryptographic verification and MFA are mechanisms. The algebra can govern which checks are required and how their results combine.
- **Caching with effects.** Write-back, persistence and asynchronous flushes are effects and state ownership, handled by a runtime (Section 14), not by ranking.
- **Queueing disciplines.** As noted in Section 16.2, real queue behaviour (extraction, cancellation, preemption) needs a mechanism beyond rank.

### 15.9 Possible long-term library layout

Illustrative only; the MVP layout in Section 11 is unchanged.

```text
policy-algebra/
├── core/          types, contracts, expressions, semantics, effects
├── primitives/    comparison, predicates, arithmetic, ranking,
│                  selection, aggregation, constraints
├── composition/   sequential, parallel, conditional, override,
│                  fallback, feedback
├── decision/      admission, allocation, placement, replacement,
│                  routing, authorization
├── state/         counters, history, transitions
├── temporal/      timers, deadlines, windows
├── stochastic/    sampling, distributions, belief
├── control/
├── adaptation/
├── verification/
└── examples/      inference, finance, operating_systems, caching,
                   networking, security, robotics
```

Domain-specific implementations remain under examples and adapters; the library holds general-purpose decision operations. Modules under `decision/` should be thin builders and output types over shared primitives — if a family module starts reimplementing ranking or filtering, that is a sign the vocabulary is missing an abstraction.

### 15.10 Research tracks

These tracks order the long-term research. They are numbered R1–R8 to avoid confusion with the implementation phases of Section 17.

| Track | Scope | Relation to implementation phases |
|---|---|---|
| R1 | Pure selection, ranking, filtering and allocation | Phases 0–3 (MVP) |
| R2 | Mathematical laws, typed composition and feasibility | Phase 4 (MVP) |
| R3 | Stateful and temporal policies | Phase 5+ |
| R4 | Authorization, arbitration and conflict resolution | Phase 5+ |
| R5 | Stochastic policies and feedback control | Phase 5+ |
| R6 | Distributed policies and coordination | Phase 5+ |
| R7 | Policy adaptation and synthesis | Phase 5+ |
| R8 | Heterogeneous compilation and hardware acceleration | Phase 5+ |

For each track, record which benchmark policies from 15.4–15.7 become expressible, which new primitives were required, and which reused existing ones. That ratio is the most direct evidence on the generality question.

---

## 16. Adaptive and stateful research roadmap

These are later extensions, not implementation tasks for the initial agent.

### 16.1 Four levels of adaptation

1. Parameter adaptation: modify validated thresholds, scoring weights or quotas.
2. Policy selection: choose one of multiple existing compositions.
3. Structural adaptation: replace subgraphs while preserving required contracts.
4. Policy synthesis: construct new policies from a bounded typed grammar and objective.

A meta-policy should evaluate candidate configurations and expected switching benefit/cost, not blindly replace a live graph. A runtime later needs atomic installation, versioning, state migration, rollback and safety checks.

### 16.2 State and temporal primitives

- Observe historical event windows.
- Update streaming estimates.
- Maintain queue or policy-local state.
- Use seeded stochastic decisions.
- Model delayed feedback and actions.
- Explicitly express relinquishing or transferring resource ownership.
- Implement deterministic reference simulation across epochs.

Queueing discipline is more than rank: actual FIFO arrival, extraction, cancellation, work-conservation and concurrency require a mechanism. Likewise SRPT needs remaining-time estimates and a preemption mechanism to express the full scheduling behavior.

### 16.3 Niche research questions

| Idea | Concrete direction |
|---|---|
| Effect-aware policy algebra | Annotate reads/writes and study when reordering or parallel execution preserves semantics |
| Compositional safety | Derive global invariants from local preconditions/resource contracts |
| Policy refinement | Decide when a replacement can admit fewer unsafe behaviors while maintaining required outputs |
| Canonical forms | Identify a restricted algebra where normalization gives predictable semantic comparisons |
| Equivalence certificates | Attach evidence for a rewrite and verify it before installation |
| Policy slicing | Compute which observations and subpolicies affect a selected action |
| Policy synthesis | Enumerate small typed graphs, reject infeasible graphs, compare against hand-designed policies |
| Multiobjective policies | Preserve partial-order/Pareto semantics without fabricating scalar scores |
| Time-aware constraints | Include deadlines, freshness, validity windows and switching costs in semantics |
| Uncertainty-aware guards | Distinguish definitely feasible, possibly feasible and infeasible decisions |
| Policy placement | Choose CPU/GPU/FPGA backend using cost and numerical contracts |
| Precision-aware lowering | Prove or bound decision error when compiling to fixed-point operations |
| Policy differential testing | Compare OCaml interpreter, future Rust backend and RTL reference vectors |
| Incremental policy execution | Recompute only dependencies of changed features with valid temporal assumptions |
| Modular resource arbitration | Compose policies sharing overlapping capacity without unsafe local reasoning |

Each hypothesis needs prior-art review, formal scope, baseline comparisons and validation before any claim of novelty. The project is an exploration of an algebra, not proof that any individual primitive or scheduling rule is new.

---

## 17. Phased implementation plan (instructions for the coding agent)

### Phase 0 — Establish the executable specification

- Inspect the repository and any existing project instructions.
- Write short ADRs for language, symbolic representation, units/identity and error semantics.
- Define exactly the valid input domain and observable semantics for the MVP.
- Initialize Dune, opam metadata, tests, formatting and a minimal module.
- Record toolchain and commands actually run.
- Implement no advanced compiler/runtime machinery.

**Exit:** reproducible minimal build/test, documented assumptions, clear typed design.

### Phase 1 — Typed data model and expressions

- Implement candidate identities and validated abstract collections.
- Establish typed keys and an adapter interface for features.
- Implement integer/Boolean terms, comparisons and Boolean expression GADT.
- Implement smart constructors and a pure interpreter.
- Define duplicate, missing-value, invalid-input and arithmetic semantics.
- Test on small fixtures.

**Exit:** typed feature access and predicates usable on two adapter record types, with explicit failures.

### Phase 2 — Decision primitives

- Implement Filter, Rank, Take, Greedy_pack and their collection invariants.
- Use a simple, correct algorithm as reference (full sort; linear greedy scan).
- Implement stable total tie-break.
- Write unit tests and property tests.

**Exit:** exact fixture outputs from Section 10, correct empty and invalid cases, budget invariant tests pass.

### Phase 3 — Composition and named builders

- Implement Id and typed Then.
- Expose public smart constructors and >>> composition syntax or documented equivalent.
- Define FIFO/LIFO/SJF/EDF/priority from core primitives.
- Build the two domain adapters and command-line example executables.
- Add inspectors and diagnostics.

**Exit:** a user can build and run a new composed policy without editing core evaluation logic; examples have no domain-specific core nodes.

### Phase 4 — Algebra laws and experimental analysis

- Implement/test lawful transformations as small documented functions, not a general-purpose optimizing compiler.
- Document side conditions and counterexamples.
- Generate bounded random test sets and prove simple invariants on paper or in docs.
- Add a tiny reference benchmark if useful.

**Exit:** property tests, explicit law definitions, and a reproducible test summary. Tag v0.1 only after meeting the definition of done.

### Phase 5 — Later, separately reviewed

- Conditional, product, guard and explicit conflict operators.
- Portable Policy IR, schema validation, and versioning.
- A constrained optimizer with differential tests.
- Rust adapter/executor only once the IR is stabilized.
- Real application integrations (Ola-RT first, then OLOWO or another domain).
- Stateful/online adaptation experiments.
- Hardware experiments on selected kernels.

Do not jump to Phase 5 to satisfy a speculative backlog item. First prove that the primitive representation is useful. Phase 5 work should be chosen from research tracks R3–R8 (Section 15.10) and justified against the benchmark catalogue.

---

## 18. Definition of done for v0.1

- [ ] Fresh checkout can build and run tests using documented commands.
- [ ] No domain-specific record types in the core.
- [ ] Policy is symbolic and inspectable, with typed input/output composition.
- [ ] Named builders reuse core ranking/filtering/selection; no copied scheduler-specific implementations.
- [ ] Immutable candidate sets, ranked collections and selections preserve explicit invariants.
- [ ] Invalid parameters and expected evaluation failures are handled explicitly.
- [ ] Stable ranking tie-break is specified and tested.
- [ ] Both domain example programs demonstrate reuse of the same primitives.
- [ ] The exact Section 10 acceptance fixture and edge cases pass.
- [ ] Greedy allocation is globally feasible in its declared single-resource model; not advertised as optimal.
- [ ] Property tests cover identities, pure-filter laws, ranking, selection and feasibility.
- [ ] Counterexamples distinguish legal and illegal rewrites.
- [ ] Public .mli interfaces/documentation explain guarantees and their limits.
- [ ] Reference examples list actual commands and observed outputs.
- [ ] No speculative hardware, FFI, DSL parser, online learning, database or distributed subsystem required.
- [ ] Unimplemented ideas are clearly labelled and not reported as complete.
- [ ] No unsafe coercions, hidden mutable global state, implicit randomness or implicit system clock in the core.

---

## 19. Working agreement for Claude / implementation agents

Treat this README as the design brief, not a pre-existing implementation. Follow the semantic requirements above. If a technical detail in an illustrative snippet conflicts with a compilable, sound design, adjust the API minimally and explain the decision.

**First implementation request:**

1. Inspect the existing project (if any) and installed OCaml toolchain; do not overwrite unrelated files.
2. Present a concise implementation plan for Phases 0–3, with architecture and choices that need owner review.
3. Initialize a small OCaml/Dune project and implement the pure typed core, reference interpreter, and tests incrementally.
4. Produce the exact fixture results before introducing optimization.
5. Implement named FIFO/SJF/EDF/priority policies using only generic primitives.
6. Show a second domain adapter that confirms the core is reusable.
7. Run build and test commands after each meaningful stage, fix failures, and report precisely what passed.
8. Document the proposed laws and a minimal set of validated properties; identify limitations.
9. Keep the focus on learning and research clarity. Prefer a small, easily understood implementation over a large framework.

Make explicit architectural decisions in ADRs. Don't silently revise semantics to make tests pass. Avoid treating tests as proofs. Stop before production integrations, stateful execution, accelerator design or a broad rewrite engine. Ask the owner before changing the fundamental language choice, adding major dependencies, or selecting an open-source license.

The expected first milestone is a working implementation of the restricted algebra, not all later research ideas. A collaborator should be able to explain why FIFO, SJF, EDF, different priorities and capacity-constrained selection are instances of a common decision language.

### North star

> **A policy is no longer opaque application code, but a typed, inspectable and composable decision object whose meaning, constraints and valid transformations can be investigated independently of its implementation.**

This is the foundation on which FFS Advanced Computing can later build the policy compiler, adaptive decision runtime and decision-oriented processor.
