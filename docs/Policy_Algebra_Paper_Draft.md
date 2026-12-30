# Policy Algebra: A Typed Compositional Framework for Executable Decision Policies

**Victor O. Olowofeso**  
FFS Advanced Computing  
Research manuscript — working draft, 30 December 2026

**Research artifact:** [olamide142/policy-algebra](https://github.com/olamide142/policy-algebra)  
**Reference revision:** [825fc956f4ab825143194bc91f3c2fc9b7823f80](https://github.com/olamide142/policy-algebra/commit/825fc956f4ab825143194bc91f3c2fc9b7823f80)

> Draft status: This manuscript describes the implemented OCaml prototype and its documented mathematical model at the pinned revision. Worked results below are derived from the repository's synthetic fixtures, not newly executed experiments. The repository includes tests and handwritten proofs or proof sketches; the statements are not machine-checked. Performance, adaptive-learning and hardware claims are research hypotheses, not established results. Author affiliation and publication details should be confirmed before submission.

## Abstract

Decision policies appear throughout computer systems: schedulers choose which request to serve, caches choose which entry to evict, admission controllers determine which work can fit available resources, and feedback controllers determine how a system should respond to its measured state. These mechanisms are often implemented independently, although many share a small set of underlying operations. We introduce **Policy Algebra**, a typed, compositional representation of executable decision policies that separates the logic of a decision from the application and mechanism that carries it out. The representation uses symbolic policy expressions, typed composition, checked arithmetic and units, explicit errors, and deterministic reference interpretation. A stateful extension represents memory updates as deltas and distinguishes sequential composition from composition against a shared initial state. Algebraic laws and their side conditions support semantics-preserving transformations, including replacing sorting followed by top-one selection with a linear scan and changing sequential stateful evaluation to shared-state evaluation when dependencies permit. An OCaml prototype demonstrates the representation through scheduling, caching, admission control, quorum selection, PID control, and epsilon-greedy bandits. We present its semantics, worked examples, evidence and limitations, and outline a research programme for structured policy optimization and heterogeneous execution. The central hypothesis is that a small, inspectable vocabulary of decision operations can provide a reusable foundation for a substantial class of adaptive decision systems, without requiring a separate implementation or an unconstrained learned policy for every application.

**Keywords:** decision policies, algebraic data types, embedded domain-specific languages, resource management, formal semantics, policy composition, adaptive systems, stochastic optimization.

## 1. Introduction

Consider three seemingly different problems:

1. An inference runtime must decide which waiting request to process next.
2. A cache must decide which object to evict.
3. A distributed service must choose an available replica.

Each problem has its own domain, application state and execution mechanism. However, their decision processes can have the same computational shape: observe candidate properties, discard ineligible candidates, order the remaining candidates, and choose one or more of them.

A FIFO scheduler orders requests by insertion sequence. Least-recently-used (LRU) eviction orders objects by their last access time. A latency-based replica selector orders available replicas by estimated latency. The quantities being compared differ, but the operations on them are similar.

A conventional implementation may combine domain-specific data access, ranking, state updates and execution inside one function. This makes it harder to extract the common decision structure, compare alternatives, verify whether a transformation is valid, and transfer a policy from one system to another.

The question motivating this work is:

> Can a relatively small, typed vocabulary of decision primitives and composition operators represent a substantial range of executable policies, while permitting their meaning, feasibility and interactions to be analysed independently of the host system?

Rather than provide a catalogue of algorithms, Policy Algebra makes policies themselves values: inspectable representations that can be constructed, combined, checked, interpreted and transformed.

For example, a policy might be written as:

```ocaml
Policy.(
  filter eligible
  >>> rank [ asc arrival_sequence ]
  >>> take 1)
```

This is an OCaml embedded domain-specific language (EDSL), not a new standalone surface language. The expression describes the decision without performing it at construction time. The application supplies the meanings of `eligible` and `arrival_sequence`, together with the current system snapshot and candidates.

### 1.1 Contributions

This paper makes the following contributions at the level of a research prototype:

1. **A typed decision representation.** Policy expressions encode input and output shapes, separating candidate sets, rankings, selections, numeric decisions, allocations and verdicts.
2. **A compositional reference semantics.** Generic operations have explicit evaluation behavior, including order, missing values, errors and deterministic tie-breaking.
3. **An account of stateful composition.** Declared memory cells, event transitions and explicit deltas allow different forms of stateful policy interaction to be distinguished.
4. **An initial equational theory.** Laws specify when policy transformations preserve observations; counterexamples explain why apparently natural transformations can be invalid.
5. **A cross-domain prototype and examples.** Identical generic expressions are instantiated for different domains, with additional examples illustrating feedback, resource feasibility and learning from events.

The long-term goal is not to replace all domain-specific algorithms. It is to detect and exploit common structure where that structure exists.

## 2. What is a policy?

A policy determines a decision from available information. In this work, a policy is neither the environment itself nor the mechanism that executes the action.

In the simplest case, let:

- $S$ be the type of a system snapshot;
- $A$ be the type of a policy's input;
- $B$ be the type of its output;
- $E$ be the set of typed evaluation errors.

A deterministic policy is interpreted as a function

$$
\llbracket p\rrbracket: S\times A\rightarrow \operatorname{Result}(B,E).
$$

The double brackets mean “the behavior obtained by evaluating the policy expression.” A result is either a successful value or an error.

For a scheduler, the input might be a collection of waiting requests and the output a selection of requests. For a controller, the output might instead be a numerical control signal. A verdict can explicitly accept or reject a decision.

This definition captures the decision step rather than a complete closed-loop model of an environment. It does not imply that evaluating a policy completes a request, executes an order, allocates physical memory or changes external state.

### 2.1 Policy, mechanism and objective

| Concept | Question | Inference example |
|---|---|---|
| State | What is currently known? | Queue, available memory and time |
| Policy | What should be done given that information? | Select requests in arrival order |
| Mechanism | How is the decision carried out? | Schedule a batch on a GPU |
| Objective | What makes the behavior desirable? | Throughput, latency or fairness |
| Constraint | What decisions are permissible? | Memory and token budgets |
| Adaptation | When should the decision rule change? | Switch scheduling policy under overload |

Separating these concepts prevents two mistakes: assuming that a feasible decision is necessarily optimal, and assuming that a policy representation is itself a learning algorithm.

## 3. The decision algebra

An algebra, in the sense used here, consists of a collection of values, operations for constructing and combining them, and laws about those operations. The term does not require a single numeric carrier set: the policy representation is many-sorted, meaning that operations connect several distinct input and output types.

### 3.1 Why algebraic data types?

An ordinary higher-order function is reusable, but its internal decision structure may be opaque to an interpreter. A symbolic policy expression retains that structure.

The core OCaml interface, [lib/policy.mli][policy], defines the type:

```ocaml
('s, 'a, 'b) Policy.t
```

The type parameters denote the snapshot, input and output. Generalized algebraic data types (GADTs) allow each constructor to describe its specific input/output types. For example, sequential composition has the type:

```ocaml
val ( >>> ) :
  ('s, 'a, 'b) t ->
  ('s, 'b, 'c) t ->
  ('s, 'a, 'c) t
```

If one policy produces a value of type `'b`, the next must consume that type. This rejects an invalid composition such as taking the first element of an unranked candidate set and then attempting to rank the resulting selection with the ordinary rank operation.

The distinction matters because decisions are not always interchangeable collections. A ranked sequence includes an ordering; a selection expresses a choice; a packing records budget use. Making the distinction explicit lets the compiler reject whole classes of malformed policy expressions.

### 3.2 Core primitives

The following summarizes the implemented vocabulary (see [policy interface][policy] and [reference semantics][semantics]). The table describes semantics rather than full OCaml type signatures.

| Primitive | Consumes | Produces |
|---|---|---|
| `id` | Any value | The same value |
| `filter` | Candidates | Candidates satisfying a predicate |
| `rank` | Candidates | Lexicographically ordered candidates |
| `take` / `first` | Ranking | A bounded selection |
| `best` | Candidates | A zero-or-one selection |
| `greedy_pack` | Ranking and scalar budget | Feasible allocation |
| `pack` | Ranking and resource budgets | Feasible multi-resource packing |
| `if_` | Input and snapshot condition | Output of the chosen branch |
| `both` | Shared input | Pair of outputs |
| `fst_` / `snd_` | Product | One component |
| `guard`, `accept`, `reject` | Policy-dependent input | Explicit verdict |
| `compute` | Snapshot context | Numerical decision |
| `aggregate` | Collection with a membership witness | Count, sum, minimum or maximum |
| `require` | Collection and aggregate condition | Verdict about that collection |

Expressions supply Boolean predicates and typed integer calculations. Features are named, adapter-supplied observations such as request duration, candidate priority or available memory. Snapshot-only context expressions cannot depend on a candidate, which prevents accidental candidate-dependent budgets.

### 3.3 Constructing familiar policies

A familiar algorithm can be defined as an expression over generic operations:

| Named policy | Expression (schematic) |
|---|---|
| FIFO | `rank [asc sequence] >>> first` |
| LIFO | `rank [desc sequence] >>> first` |
| Shortest job first | `rank [asc duration; asc sequence] >>> first` |
| Earliest deadline first | `rank [asc deadline; asc sequence] >>> first` |
| Highest priority | `rank [desc priority; asc sequence] >>> first` |
| Least slack | `rank [asc (deadline - now - remaining); asc sequence] >>> first` |
| Best fit | Filter feasible resources; rank by unused capacity; select first |

The named constructors in [lib/named.mli][named] implement many of these patterns without an application-specific type. FIFO is not identical to earliest arrival time: the former uses the order of insertion into a queue, while the latter uses timestamps that may coincide.

All rankings resolve remaining ties by ascending candidate identity. This provides a deterministic total ranking when the declared feature values are well-defined.

## 4. Worked example: scheduling and allocation

The repository's [inference adapter][inference] supplies the following fixture. All quantities are synthetic. The available memory budget is five units.

| Request | Queue sequence | Estimated duration (ticks) | Deadline (tick) | Priority | Memory cost |
|---|---:|---:|---:|---:|---:|
| A | 1 | 7 | 30 | 9 | 8 |
| B | 2 | 3 | 25 | 3 | 3 |
| C | 3 | 3 | 20 | 8 | 2 |
| D | 4 | 10 | 40 | 5 | 6 |

### 4.1 Selection is not feasibility

FIFO selects A because its insertion sequence is smallest. But A requires eight memory units, more than the budget of five. A selection rule alone does not establish that the decision can be executed.

Introduce feasibility before ranking:

```ocaml
let fits = Expr.(le f.cost (ctx f.capacity))

let feasible_fifo =
  Policy.(filter fits >>> Named.fifo ~sequence:f.sequence)
```

Here, `f` represents the common abstract features declared by the [acceptance examples][acceptance]. Filtering leaves B and C. FIFO then selects B. The same feasible candidates, ranked by descending priority, yield C.

### 4.2 Packing more than one request

A batch scheduler may select several requests:

```ocaml
Policy.(
  rank [ desc f.priority ]
  >>> greedy_pack ~cost:f.cost ~budget:f.capacity)
```

The priority ranking is A, C, D, B. The packing algorithm scans this order and accepts a candidate only if its cost fits the remaining budget.

| Step | Candidate | Cost | Decision | Remaining |
|---|---|---:|---|---:|
| Initial | — | — | — | 5 |
| 1 | A | 8 | Skip | 5 |
| 2 | C | 2 | Accept | 3 |
| 3 | D | 6 | Skip | 3 |
| 4 | B | 3 | Accept | 0 |

The result is C, B, in ranking order, with all five memory units used.

### 4.3 Cross-domain reuse

The same acceptance definitions are run against a [work-allocation adapter][work] whose candidates are jobs J1–J4 and whose budget is measured in monetary credits rather than memory units. The abstract feature values mirror the inference fixture, but the underlying OCaml record types and measurement units differ.

| Policy | Inference requests | Work allocation |
|---|---|---|
| FIFO | A | J1 |
| SJF, queue-order tie-break | B | J2 |
| EDF | C | J3 |
| Highest priority | A | J1 |
| Filter feasible, then FIFO | B | J2 |
| Filter feasible, then highest priority | C | J3 |
| Priority-ranked packing | C, B | J3, J2 |

These outputs are derived directly from the two fixtures and shared acceptance definitions. They demonstrate reuse across two controlled representations, not statistical evidence of generality across arbitrary production applications.

The important result is that neither the FIFO definition nor the packing algorithm needs to know the meanings of a request, a job, a memory unit or a credit.

## 5. Feasibility and multi-resource decisions

A single scalar budget is insufficient for many real-world resource-allocation decisions.

Let candidate $i$ require $a_{ji}$ units of resource $j$, and let $b_j$ be the available budget. Let $x_i=1$ if candidate $i$ is selected and zero otherwise. The basic feasibility condition is

$$
Ax\le b,\qquad x\in\{0,1\}^n.
$$

Here, $A$ is a nonnegative resource-demand matrix, $b$ is a nonnegative vector of available resources, and $x$ describes the selection.

The implementation's `Policy.pack` evaluates candidates in ranking order. A candidate is selected only if it fits every remaining resource budget.

### 5.1 Node admission example

The repository's [node-admission example][node] ranks jobs by descending priority, then insertion order, and packs them under CPU, memory and GPU constraints:

```ocaml
Policy.(
  rank [ desc (Expr.field priority); asc (Expr.field seq) ]
  >>> pack
        [
          resource "cpu" ~cost:(Expr.field cpu)
            ~budget:(Expr.ctx_field cpu_free);
          resource "memory" ~cost:(Expr.field mem)
            ~budget:(Expr.ctx_field mem_free);
          resource "gpu" ~cost:(Expr.field gpus)
            ~budget:(Expr.ctx_field gpu_free);
        ])
```

For the node with 4,000 millicpu, 16,384 MiB and one GPU, the fixture produces the following derived trace:

| Job | Priority | CPU | Memory (MiB) | GPUs | Decision |
|---|---:|---:|---:|---:|---|
| train | 9 | 2,000 | 8,192 | 1 | Accept |
| finetune | 8 | 1,000 | 4,096 | 1 | Skip: GPU unavailable |
| etl | 5 | 1,500 | 6,144 | 0 | Accept |
| report | 5 | 500 | 2,048 | 0 | Accept |
| backup | 1 | 500 | 512 | 0 | Skip: CPU and memory unavailable |

The selected jobs use 4,000 millicpu, 16,384 MiB and one GPU.

### 5.2 A feasibility invariant

Let $\rho_i$ denote the remaining resource vector after processing $i$ candidates, initially $\rho_0=b$. If candidate $i$ is selected, its demand vector is subtracted; otherwise the vector is unchanged.

Because an acceptance requires componentwise demand no greater than the remaining budget, induction gives

$$
0\le\rho_i\le b.
$$

For each resource, total selected demand equals $b_j-\rho_{n,j}$, and therefore does not exceed its budget. The prototype also includes a replay-based verifier for the recorded packing ([multi-resource semantics][multi]).

This is a feasibility guarantee within the model, not a proof that the greedy policy maximizes utility, value, cardinality or fairness. For example, with capacity four, accepting one cost-four item of utility five may prevent selecting two cost-two items of utility four each. The greedy result is feasible but has utility five instead of eight.

## 6. Composition laws and optimization

A policy language is more than a collection of reusable functions when it enables reasoning about the structure and meaning of a policy.

### 6.1 Sequential composition

Given compatible checked expressions $p:A\to B$ and $q:B\to C$ under a common snapshot, sequential composition evaluates $p$ first. On success it evaluates $q$ on the resulting value; on failure it propagates the first error.

The identity and associativity laws are:

$$
\text{id}\mathbin{>>>}p\equiv p
\equiv p\mathbin{>>>}\text{id}
$$

$$
(p\mathbin{>>>}q)\mathbin{>>>}r
\equiv p\mathbin{>>>}(q\mathbin{>>>}r).
$$

Here, exact equivalence compares returned values or errors, not execution traces. The laws assume the stated observation model.

### 6.2 Different notions of agreement

An optimizer must know what it is allowed to change. The [algebra-law specification][laws] distinguishes:

| Relation | Meaning |
|---|---|
| Decision compatibility | On inputs where both succeed, their outputs agree |
| Success-preserving equivalence | Same successful inputs and equal outputs on them |
| Exact equivalence | Same output or same error on every valid input |

Decision compatibility is not transitive when failures are permitted: a policy that always fails is compatible with any second policy under that definition. Consequently, it cannot justify an unrestricted chain of rewrites.

An illustrative counterexample is filter fusion:

```
filter p >>> filter q
              ↓
filter (p && q)
```

The original evaluates predicate p for all candidates before evaluating predicate q for the survivors. The fused expression performs both evaluations candidate by candidate. Even with pure features, if both expressions can fail, the first reported error may differ. The implementation only fuses filters when involved features are declared pure and when the requested rewrite guarantee permits the weaker error behavior.

### 6.3 Replacing a sort with a scan

Consider:

```ocaml
rank keys >>> take 1
```

If the final output requires only the best candidate, sorting the complete input is unnecessary. The prototype's equivalent `best keys` evaluates the same ranking keys in the same order and uses the same tie-break rule. It can find the minimum under that order in one scan.

For n candidates and a fixed number of keys, ordinary comparison sorting requires O(n log n) comparisons in the general case, while a scan takes O(n). The scan can avoid materializing a sorted collection (although evaluating feature keys or collecting a trace can still allocate memory). These are algorithmic complexity observations, not measured speedup claims.

The transformation is implemented by the [rewrite module][rewrite]. Other available rewrites include dropping identity operations and folding literal conditions. This is an initial rule-based optimizer, not yet a general optimizing compiler.

## 7. Stateful policies

Some decisions depend on information accumulated over time. A simple snapshot may contain current queue or resource state but does not necessarily contain the policy's own history.

Examples include round-robin scheduling, cache replacement, rate limiting, retry timers, integral control, and reward estimation.

Introduce a policy memory type $M$. A stateful policy produces both a decision and a proposed memory delta:

$$
\llbracket P\rrbracket(s,m,X)
\in\operatorname{Result}(B\times\Delta M,E).
$$

Let $m\oplus\delta$ mean applying delta $\delta$ to memory $m$. The host decides whether to keep the proposed next memory.

The prototype separates three operations:

1. Compute a decision with the ordinary typed policy language.
2. Observe the outcome and compute symbolic memory updates.
3. Apply the updates to produce proposed memory, without committing application resources.

An event transition can also update memory without requiring a decision. This distinction is necessary when learning or history changes happen after observations such as completions, cache accesses or received rewards.

### 7.1 LRU and LFU as composed policies

The [cache example][cache] defines LRU conceptually as:

```
decide:      rank by ascending last_access, take first
on_access:   last_access[accessed_key] := now
```

LFU changes the decision ordering and adds a count:

```
decide:      rank by ascending access_count,
             then ascending last_access, take first
on_access:   count[accessed_key] := count[accessed_key] + 1
             last_access[accessed_key] := now
on_eviction: count[evicted_key] := 0
```

For an illustrative cache containing A, B and C with last-access ticks 2, 5 and 7, LRU selects A. Accessing A at tick 8 changes its timestamp, so the next LRU decision selects B. Cache membership, capacity enforcement and actual replacement remain part of the surrounding cache mechanism.

### 7.2 Sequential versus shared-state composition

Let A and B be two checked stateful policies, and suppose each returns an output and a delta.

**Sequential composition** evaluates A on memory m, then B on memory after applying A's delta. It returns both outputs and a combined delta in which later writes override earlier writes to the same cell.

**Shared-state composition** (named `Compose.par` in the implementation) evaluates both against the original memory m, returns both outputs and merges disjoint deltas. Overlapping writes produce a conflict error.

Suppose memory begins with x=10 and y=0. Let A propose x:=x+5, and B propose y:=2x.

| Composition | B observes | Final x | Final y |
|---|---:|---:|---:|
| Sequential | 15 | 15 | 30 |
| Shared-state | 10 | 15 | 20 |

Shared-state composition defines what each component observes. It does not by itself establish that the reference interpreter executes components concurrently on different processing units.

### 7.3 A non-interference law

Let R(B) denote the declared memory footprint that B may read, W(A) the footprint A may write, and W(B) the footprint B may write. A sufficient non-interference condition is

$$
W(A)\cap(R(B)\cup W(B))=\varnothing.
$$

Under the model's memory-cell, deterministic-getter and dependency assumptions, this condition establishes that B cannot observe A's writes and that their proposed deltas do not overlap. Thus sequential and shared-state composition have the same observable result in the model. The reasoning is:

1. Both evaluations of A begin in the same state.
2. B observes no declared cell changed by A.
3. B therefore has the same decision and delta in either composition (including the modeled failure behavior).
4. Disjoint deltas can be merged without replacing each other's writes.

The [stateful law document][state-laws] states this as P3; P7 uses it inside a conditional `seq_to_par` rewrite. Unknown dependency footprints are conservatively treated as interfering. The law is stated over observable memory cells and depends on lawful adapters, not on arbitrary OCaml closures or arbitrary equality of hidden memory representations.

This law offers a bridge from policy semantics to future execution planning. A runtime could use proven independence to schedule components concurrently, subject to a separate backend correctness and cost analysis.

## 8. Other decision families

Selection is only one decision family. The repository includes several examples that motivate a broader vocabulary.

### 8.1 Quorum selection

The [quorum example][quorum] chooses k available replicas in ascending latency and rejects the decision if fewer than k can be selected:

```ocaml
Policy.(
  filter available
  >>> rank [ asc latency ]
  >>> take k
  >>> require Of_selection Count Ge (Expr.int (Int64.of_int k)))
```

Taking k elements does not by itself guarantee a quorum of size k: if only two replicas are available and k is three, ordinary top-k succeeds with two. The aggregate requirement supplies the missing semantic constraint. Network transport, replica consistency and failure detection are outside this decision expression.

### 8.2 Numerical control

The [PID controller][pid] illustrates a numerical decision rather than ordering candidates. A conventional discrete controller computes an error e from setpoint and measurement, accumulates an integral term I and estimates the derivative from the previous error. Its output is based on

$$
u_t=K_p e_t+K_i I_t+K_d(e_t-e_{t-1})/\Delta t.
$$

The implemented version uses integer-scaled gains, explicit rounding, integral clamping and output clamping; it updates the integral and previous error in memory. Dimensional checks enforce the consistency of quantities entering arithmetic operations. The plant dynamics and tuning of gains are separate concerns.

### 8.3 Learning from reward events

An [epsilon-greedy bandit example][bandit] demonstrates explicit stochastic inputs and memory updates. The policy tracks a pull count and accumulated reward for each arm. During exploitation, it ranks arms using their scaled sample-mean estimates. During exploration, it ranks using deterministic pseudorandom scores derived from a caller-supplied seed.

When a reward event arrives, the corresponding arm's pull count increases by one and its total reward increases by the observed reward. The next decision uses the updated estimates.

In the ideal epsilon-greedy model, exploration occurs with probability epsilon and the exploitation branch selects a best estimated arm. The actual prototype uses finite pseudorandom draws, integer comparisons and identity tie-breaking, so exact independent uniform arm selection is not asserted. The distinction between ideal random variables and the implemented deterministic generator is documented in [randomness.md][randomness].

This example demonstrates that learning-related behavior can be expressed through policy composition and state transitions, without claiming that the prototype implements general reinforcement learning.

## 9. Implementation and safety boundaries

### 9.1 Architecture

```
Application adapter
    |  snapshot, candidates, feature declarations, memory schema
    v
Symbolic expressions and typed policy constructors
    |
    v
Validation ------> typed validation diagnostics
    |
    v
Checked policy / checked composition
    |
    v
Reference interpreter -----> trace, decision, proposed memory
    |
    v
Runtime validation -------> reject stale or infeasible proposal
    |
    v
Application-specific execution and commit
```

OCaml is the reference implementation language. Its GADTs, pattern matching, immutable data and module interfaces support the distinction between symbolic policy representation and checked executable values. A [proposal][proposal] records the decision, policy description, static feature usage, trace and snapshot version. Its current built-in freshness check compares snapshot versions; actual authoritative resource revalidation, reservation and application commit are the runtime's responsibility.

### 9.2 What is enforced, and where?

| Guarantee or obligation | Enforcement mechanism |
|---|---|
| Input/output shape compatibility | OCaml type indices |
| Snapshot-only budget scope | Expression types |
| Counts, dimensional compatibility and metadata | Check pass before evaluation |
| Valid composition and transitions | Abstract checked types |
| Conflicting memory writes | Structured cell identities and delta checks |
| Unknown dependencies block unsafe rewrites | Conservative footprint analysis |
| Integer overflow, zero division, missing features | Explicit evaluation errors |
| Declared purity, freshness, lineage and ranges | Feature contracts, optional registry and audit |
| Actual purity and lawful memory adapter behavior | Adapter obligations; audit provides diagnostic evidence |
| Resource feasibility at actual execution time | Host validation and commit protocol |

The hardening revision introduces explicit schema-owned cell identities to avoid collisions between unrelated locations, preserves numeric output units through outcomes, and separates checking from execution. It also records evidence levels for laws. See [implementation.md][implementation], [feature contracts][contracts] and the [hardening commit][revision].

The reference interpreter uses signed 64-bit integers with checked arithmetic and explicit rounding. It does not provide a complete fixed-point or rational arithmetic theory. Units support a dimensional algebra but do not fully distinguish timestamps from durations or provide arbitrary unit conversions.

## 10. Evidence and research evaluation

### 10.1 What exists in the repository

The artifact contains unit tests, randomized property tests, independent reference comparisons for selected examples, counterexamples to invalid laws, and compile-fail cases for ill-shaped policies. The [test runner][tests] registers primitive, algebra, arithmetic, stateful, event, contract, packing, randomness and hardening suites, alongside an experimental pipeline sketch. The [development guide][development] documents commands and the toolchain.

The documented generality benchmark contains 29 policy cases. Its latest recorded table reports:

| Domain | Fully expressible | Decision step only | Not expressible | Total |
|---|---:|---:|---:|---:|
| Resource management | 9 | 1 | 2 | 12 |
| Networking and reliability | 2 | 3 | 3 | 8 |
| Authorization | 0 | 1 | 1 | 2 |
| Learning and control | 3 | 0 | 4 | 7 |
| Total | 14 | 5 | 10 | 29 |

The [generality document][generality] retains a Phase 5g heading but includes notes on the later multi-resource packing capability. “Fully expressible” uses the repository's own definitions (including adapter-supplied features), not an independent validation that an end-to-end application is complete. Multi-resource feasibility is expressible; fair-share allocation and multi-node placement remain gaps.

### 10.2 Evidence discipline

A handwritten proof establishes a result about a mathematical model under its assumptions. A proof sketch identifies the central argument but may leave routine cases implicit. A test provides evidence that a particular executable implementation satisfies a property over tested inputs. A contract describes behavior required of the external adapter. None of these is interchangeable.

The manuscript does not claim a machine-checked semantics-preservation theorem for the OCaml code, independently reproduced test counts, production readiness, or competitive performance.

### 10.3 Reproducing the artifact

The following commands are based on the pinned repository's development instructions. They require the stated OCaml/opam toolchain and access to the repository.

```bash
git clone https://github.com/olamide142/policy-algebra.git
cd policy-algebra
git checkout 825fc956f4ab825143194bc91f3c2fc9b7823f80

# Use an OCaml >= 5.3 opam switch.
opam install . --deps-only --with-test
dune build
dune test
QCHECK_SEED=1234 dune test --force

dune exec examples/inference_demo.exe
dune exec examples/work_demo.exe
dune exec examples/stateful_demo.exe
dune exec bench/bench.exe
```

The library source and examples were inspected at the cited commit for this draft. The commands above were not executed in the manuscript preparation environment. A publication revision should record the actual command outputs, test counts, seeds, environment and benchmark details.

### 10.4 Proposed experiments for a publishable evaluation

| Research question | Experiment | Primary evidence |
|---|---|---|
| Can one algebra express diverse decisions? | Expand and independently audit the 29-case suite | Coverage, core changes required, adapter burden |
| Are composed policies correct? | Differential tests against standalone reference implementations | Output, error and invariant agreement |
| Are rewrites semantics-preserving in practice? | Generate typed policies and compare before/after evaluation | Counterexamples and exact equivalence checks |
| Do optimizations reduce cost? | Compare rank/take with best across sizes and tie distributions | Latency, allocations, complexity scaling |
| Does representation enable cross-domain reuse? | Add domains without modifying the core | Reuse rate, extension changes, domain-specific work |
| Can structured adaptation compete with learning? | Evaluate policy selection and parameter tuning against static and RL baselines | Reward, SLO violations, sample efficiency, switching cost |

To evaluate the first question fairly, include negative cases and policies that genuinely require new mechanisms. Counting a policy as supported merely because an arbitrary adapter callback implements the difficult part would overstate the algebra's expressiveness.

## 11. From policy algebra to adaptive decision systems

The prototype currently concentrates on representation, execution and semantics. An eventual structured policy optimizer would choose among policies rather than merely evaluate one.

Let $\mathcal P$ be the set of valid policy expressions under a chosen feature schema and type system. Let $J(p)$ be the long-term performance of a policy in a specified environment. Then a research objective is

$$
p^*\in\arg\max_{p\in\mathcal P_{\mathrm{feasible}}}J(p),
$$

when a maximum is attained. The feasible set may enforce safety constraints, application obligations, and implementation limits. Long-term performance depends on environment transitions, not just immediate output quality.

This framework does not prescribe one optimization method. It admits parameter tuning, combinatorial search, program synthesis, stochastic optimization and reinforcement learning when appropriate. It may reduce the amount of behavior that needs to be learned from scratch by incorporating existing decision structure into the search space. Conversely, restricting the policy language can exclude better solutions, and combinatorial search over expressions can become prohibitive.

### 11.1 A motivating inference-runtime application

In an overload-prone inference system, a structured policy family might combine admission control, scheduling priorities and resource packing. Rather than learning every individual decision with a neural network, a meta-policy could select or tune the composition in response to workload observations.

For example, a future adaptive runtime could choose between FIFO-based and deadline-based admission and scheduling compositions. Adaptation would need to account for uncertainty, detection delays, backlog, and switching overhead. In a simplified finite-horizon formulation, switching from p to q is attractive only when the expected performance improvement over the relevant horizon exceeds the cost of switching, subject to safety constraints.

This is a hypothesis for future experiments in Ola-RT. It is not implemented adaptive policy synthesis in the pinned revision. The existing conditional branches and bandit example provide building blocks, not a complete adaptive inference scheduler.

### 11.2 Optimization and hardware execution

The same policy representation could support a compiler with several stages:

```
Policy expression
   -> validation and dependency analysis
   -> algebraic rewriting
   -> cost-aware lowering
   -> CPU / SIMD / GPU / FPGA backend
   -> runtime-mediated execution and commit
```

A filter can potentially map to parallel predicate evaluations, ranking to comparisons, best selection to a reduction, and a vector budget check to arithmetic and comparators. Stateful dependencies determine when operations must be ordered. Irregular data access, complex optimization and authoritative state commits may be better performed on the runtime.

The allocation of operations to hardware requires a cost model that includes communication, memory access, circuit resources, numerical representation and latency. No GPU, FPGA, portable executable policy IR or complete hardware compiler is demonstrated in the current repository. Also, arbitrary adapter-supplied feature getters are not automatically portable or synthesizable.

The wider research programme therefore separates three questions: **what a policy means**, **which policy performs best in its environment**, and **how to execute it efficiently**.

## 12. Related work and positioning

The project lies at the intersection of programming languages, policy specification, operations research and adaptive systems.

**Compositional programming.** Hughes's arrows provide a general way to structure computations through compositional interfaces [2]. The typed sequential and product operations used here have clear connections to that tradition. Generic composition itself is not the novel claim; this work investigates decision-specific typed operations, their failure and feasibility semantics, and their stateful interactions.

**Policy-based management.** Ponder expresses management and security policies with a structured declarative language [3]. Policy Algebra shares the motivation to separate specification from enforcement but currently concentrates on executable decision functions, candidate selection, budget constraints and numeric outputs rather than claiming equivalent coverage of management obligations or authorization.

**Network policy algebras.** NetKAT gives network programs formal semantics and an equational theory with soundness and completeness results for its language [4]. It illustrates the value of rigorous algebraic foundations for policy analysis and compilation. Policy Algebra explores other decision families, but the current prototype has not established comparable completeness results.

**Sequential decisions and stochastic optimization.** Powell's unified treatment of stochastic optimization identifies four broad policy classes: direct policy functions, cost-function approximations, value-function approximations and direct lookahead [5]. This motivates a broader executable policy representation, rather than equating policy optimization with one learning method. The current algebra supports direct symbolic rules and limited greedy decisions; it does not yet implement all four classes as general solving mechanisms.

**Structured reinforcement learning.** Sutton and Barto provide the standard treatment of reward-driven sequential decision learning [6]. Verma et al. represent learned policies as interpretable programs and use a neural policy to guide program search [7]. Andreas et al. learn reusable subpolicies organized through policy sketches [8]. Both establish precedents for structured policy representations and reuse in reinforcement learning. Policy Algebra's proposed emphasis is a typed, domain-independent decision vocabulary with explicit feasibility, state, failure behavior and algebraic transformations, usable whether policies are designed, optimized or learned.

The research contribution must ultimately be distinguished from these and other relevant systems through a fuller literature survey, precise comparative evaluation and stronger formal results. We do not claim that symbolic policies, policy composition, or structured learning are new in isolation.

## 13. Limitations and threats to validity

1. **Expressiveness is bounded.** The repository lacks general graph traversal, multi-node assignment, full authorization verdict combination, Bayesian inference, general reinforcement learning and model-predictive optimization.
2. **Adapters can conceal complexity.** A feature getter might implement substantial domain logic. Expressibility assessments should report the work delegated to adapters.
3. **Assumption dependence.** Purity, determinism and correct memory lenses are contracts, not properties automatically established for arbitrary host functions.
4. **Feasibility is snapshot-relative.** The runtime must validate authoritative current state before applying a decision.
5. **Randomness is finite and deterministic.** Reproducible pseudorandom draws do not establish exact statistical independence.
6. **Numerical scope is limited.** Checked integer arithmetic and units do not amount to a general continuous numerical optimization system.
7. **Stateful dataflow is limited.** Whole-policy composition currently shares candidate input and returns paired results; general dependent stateful input/output pipelines remain experimental.
8. **Evidence is preliminary.** The example fixtures are small and synthetic, laws are not machine-checked, and the manuscript has no independently executed benchmarks or production workload results.
9. **Portability is future work.** A portable IR, reproducible cross-language execution and hardware semantics remain to be developed.

## 14. Conclusion

Many decision policies can be understood as compositions of smaller operations. By representing these operations explicitly, separating decision semantics from execution, and stating when transformations are valid, Policy Algebra provides an initial foundation for reusable executable policies.

The OCaml prototype demonstrates typed composition across scheduling, feasibility, caching, numeric control and elementary learning-related decisions. Its stateful extension makes memory interaction explicit and supports a non-interference law relevant to future compilation. Its limitations also clarify the work ahead: expanding representational coverage, verifying adapter assumptions and transformations, establishing an effective policy search space, and evaluating adaptation under realistic workloads.

The long-term research question is not merely how to implement more policies, but how to identify, reason about, optimize and execute the computational structure shared by decision-making systems.

## References

[1] V. O. Olowofeso. *Policy Algebra: research prototype*, 2026. Source artifact at commit [825fc956f4ab825143194bc91f3c2fc9b7823f80][revision]. [Repository](https://github.com/olamide142/policy-algebra).

[2] J. Hughes. “Generalising monads to arrows.” *Science of Computer Programming*, 2000. [Publisher record](https://www.sciencedirect.com/science/article/pii/S0167642399000234).

[3] E. Lupu, M. Sloman, N. Dulay, and N. Damianou. “Ponder: Realising enterprise viewpoint concepts.” *EDOC*, 2000, pp. 66–75. [DOI: 10.1109/EDOC.2000.882345](https://doi.org/10.1109/EDOC.2000.882345).

[4] C. J. Anderson, N. Foster, A. Guha, J.-B. Jeannin, D. Kozen, C. Schlesinger, and D. Walker. “NetKAT: Semantic Foundations for Networks.” *POPL*, 2014. [Author publication page](https://www.ccs.neu.edu/~arjunguha/main/papers/anderson-netkat.html).

[5] W. B. Powell. “A unified framework for stochastic optimization.” *European Journal of Operational Research*, 275(3), pp. 795–821, 2019. [DOI: 10.1016/j.ejor.2018.07.014](https://doi.org/10.1016/j.ejor.2018.07.014).

[6] R. S. Sutton and A. G. Barto. *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press, 2018. [Publisher record](https://mitpress.mit.edu/9780262039246/reinforcement-learning/).

[7] A. Verma, V. Murali, R. Singh, P. Kohli, and S. Chaudhuri. “Programmatically Interpretable Reinforcement Learning.” *ICML*, PMLR 80, pp. 5045–5054, 2018. [Paper](https://proceedings.mlr.press/v80/verma18a.html).

[8] J. Andreas, D. Klein, and S. Levine. “Modular Multitask Reinforcement Learning with Policy Sketches.” *ICML*, PMLR 70, pp. 166–175, 2017. [Paper](https://proceedings.mlr.press/v70/andreas17a.html).

## Appendix A. Artifact map

The following links are pinned to the reference revision so future repository changes do not silently alter the evidence for this manuscript.

| Component | Repository location |
|---|---|
| Core representation | [Policy interface][policy], [named policies][named] |
| Pure semantics and laws | [Reference semantics][semantics], [algebra laws][laws] |
| Stateful semantics | [Stateful laws][state-laws], [composition interface][compose] |
| Optimization | [Rewrite interface][rewrite] |
| Cross-domain cases | [Acceptance definitions][acceptance], [inference][inference], [work allocation][work] |
| Multi-resource allocation | [Node admission][node], [packing semantics][multi] |
| Stateful examples | [Cache][cache], [PID][pid], [bandit][bandit] |
| Quorum | [Quorum][quorum] |
| Proposal boundary | [Proposal interface][proposal] |
| Feature guarantees | [Feature contracts][contracts] |
| Randomness | [Randomness specification][randomness] |
| Evaluation | [Generality benchmark][generality], [test runner][tests], [development guide][development] |

## Appendix B. Remaining work before submission

- [ ] Confirm author list, affiliations and artifact licensing.
- [ ] Decide target venue and reduce or expand manuscript to fit its format.
- [ ] Run the pinned build and tests from a clean checkout; record exact results.
- [ ] Audit all stated laws and assumptions against the implementation; consider machine-checking selected laws.
- [ ] Add a reproducible empirical evaluation of cross-domain reuse and rewrite cost.
- [ ] Expand related work on typed embedded languages, policy algebra, effect systems, schedulers, and structured policy optimization.
- [ ] Add comparisons with independent baseline implementations and explicitly describe adapter work.
- [ ] Archive an identified release with reproducibility instructions and a stable citation.
- [ ] Remove draft-status markers only once the relevant evidence has been collected.

[revision]: https://github.com/olamide142/policy-algebra/commit/825fc956f4ab825143194bc91f3c2fc9b7823f80
[policy]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/lib/policy.mli
[named]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/lib/named.mli
[semantics]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/semantics.md
[laws]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/algebra-laws.md
[state-laws]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/stateful-semantics.md
[compose]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/lib/compose.mli
[rewrite]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/lib/rewrite.mli
[acceptance]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/examples/acceptance.ml
[inference]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/examples/inference_requests.ml
[work]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/examples/work_allocation.ml
[node]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/examples/node_admission.ml
[multi]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/multi-resource.md
[cache]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/examples/cache.ml
[pid]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/examples/pid.ml
[bandit]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/examples/bandit.ml
[quorum]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/examples/quorum.ml
[proposal]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/lib/proposal.mli
[contracts]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/feature-contracts.md
[randomness]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/randomness.md
[generality]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/generality.md
[tests]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/test/main.ml
[development]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/development.md
[implementation]: https://github.com/olamide142/policy-algebra/blob/825fc956f4ab825143194bc91f3c2fc9b7823f80/docs/implementation.md
