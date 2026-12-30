# Proposal: a portable intermediate representation (IR)

Status: **proposal only; not implemented.** The owner has held the portable IR until the formal milestones are reviewed (M1–M3: ADR 0024; M4: ADR 0025). This document is for that review. Nothing in `lib/` depends on it, and no code, schema or serializer exists. Every decision below is open until the owner accepts it.

## 1. Purpose and scope

A portable IR is a serialized form of a checked policy: pure or stateful, with its compositions. Another implementation (an interpreter in another language, a compiler, a hardware lowering) could load it and evaluate it with **exactly** the semantics of the reference. "Exactly" means equal results, errors included, as `≡` is defined in [algebra-laws.md](../algebra-laws.md).

**In scope for a first version:**
- typed policy syntax (`Policy.t`) and expressions (`Expr.t`), including context expressions;
- feature declarations, with structured identities, types, units, dependency classes and contracts;
- memory schemas (registers, tables), transitions, stateful policies, `par`/`seq` compositions and event transitions;
- the exact evaluation semantics, by reference to the Lean model (§8);
- versioning of the format, of the semantics, and of the random draw.

**Out of scope:** optimization, lowering, hardware targets, runtime adapters (how getters are supplied), wire transport, and authorization of who may load a policy.

**Non-goal:** replacing the OCaml library. It stays the reference implementation, and the Lean model stays the specification. An IR loader is a third artefact, held to both by the conformance tests (§10).

## 2. Requirements

| # | Requirement | Why |
|---|---|---|
| IR1 | Every construct of `Policy.t`, `Expr.t`, `Transition.t`, `Stateful.t` and `Compose.t` has exactly one encoding | No ambiguity between implementations |
| IR2 | Decoding, then type and unit checking, accepts exactly the policies that `Check.policy` (and `Transition.check`, `Stateful.check`, `Compose.check`) accept | Executing an unchecked policy is impossible in OCaml (ADR 0015); the IR must keep that |
| IR3 | Evaluating a decoded policy gives what the reference gives: value, rejection, empty selection, or the same error kind | `≡`, with failure, rejection, empty selection and success kept distinct (M4) |
| IR4 | Identity is structural and stable across processes | Schema identities are process-local today ([implementation.md](../implementation.md) §9) |
| IR5 | The encoding is canonical: one byte string per policy | Content hashes, caching, signatures, reproducible builds |
| IR6 | A reader rejects what it does not understand | No silent reinterpretation across versions |
| IR7 | Analysis results, if carried, are claims that a consumer may re-check, never trusted inputs | Node-specific S1 is proved relative to an environment, and that environment must be the consumer's |

## 3. Document structure

An IR document is one value with these top-level fields, in this order:

| Field | Content |
|---|---|
| `format` | the string `"policy-algebra-ir"` |
| `format_version` | `MAJOR.MINOR` (§9) |
| `semantics_version` | the version of the evaluation semantics (§9) |
| `rng` | the draw algorithm's identifier and version, e.g. `"fnv1a-splitmix64/1"` (§8.6) |
| `features` | feature declarations (§4), sorted by identity |
| `schemas` | memory schemas: registers and tables (§6.2), sorted by identity |
| `streams` | random stream names used, with the component that owns each |
| `body` | a policy, a stateful policy, or a composition (§5, §6) |
| `annotations` | optional, non-normative (§7.3) |

## 4. Structured feature identifiers

Today a feature's identity is `Feature.Id.t = { namespace; name; scope; ty; measure }`; errors print it as `namespace.name`. In the IR a feature is **never** referred to by a printed string. Each declaration is a record:

```text
feature {
  id:        { namespace: "conf", name: "a" }      -- two strings, no separator
  scope:     candidate | snapshot
  type:      int64 | bool
  unit:      <canonical unit> (§4.2)
  depends:   { purity: pure | unknown_effects,
               reads: anything | domain | memory <location> | outcome <field> }
  contract:  optional (§4.3)
}
```

References inside expressions use the index of the declaration in the sorted `features` list, or the `{namespace, name}` pair. Which of the two is open (Q3).

### 4.1 Identity rules
- Two declarations with the same `{namespace, name}` but different scope, type or unit are a `Feature_conflict`, as in OCaml.
- Reserved namespaces (`memory`, `outcome`) may appear only in features the library defines (`Env`). The IR encodes those by role, not by name: `register <schema, name>`, `table <schema, name>`, `selected_count`, `accepted`, `output`, `was_selected`.
- Strings are UTF-8 and compared as byte sequences. Whether names must be in Unicode NFC is open (Q5).

### 4.2 Units
A unit is its canonical form (`Value.Measure.normalize`): a list of `(base unit, nonzero integer exponent)`, sorted by base name, with no repeated base. `Unitless` is the empty list. The typing rules are those of `Expr.measure` and `Check`:
- `+`, `−`, `min`, `max` and comparisons need equal units;
- `×` adds exponents, `÷` subtracts them;
- `mul_div a b c` has unit `a·b/c`;
- a register's unit must match the unit of every value written to it (ADR 0018).

There are no conversions between base units, as in the library.

### 4.3 Contracts
A contract (`Contract.t`) carries:
- missingness (`never_missing` | `may_be_missing`);
- determinism (`deterministic` | `volatile <reason>`);
- an optional range `[lo, hi]` of 64-bit integers;
- an optional freshness bound.

A contract has two roles, which the IR must keep apart:
1. **an assumption** for the range analysis (A4), under which V1 and node-specific S1 are proved;
2. **a run-time obligation**, checked at ingestion if the loader is asked to (`Stale_feature`, `Contract_violation`).

A loader that elides checks on the strength of a contract must also enforce that contract on inputs, or state that it trusts the adapter. This is the same obligation as A4.

## 5. Types and syntax

### 5.1 Types
The type universe is the Lean model's `Ty` (`formal/PolicyAlgebra/Policy.lean`):
- value types `int64`, `bool`, `rat`;
- collection types `set`, `ranked`, `sel`, `alloc`, `packing`;
- `verdict t`, `pair a b`.

A policy node has an input and an output type, and decoding type-checks the tree: Conformance.lean's reader is a working prototype of this check. `reject` and `accept` carry their output type explicitly, because it cannot always be inferred from the input.

### 5.2 Expressions
One node per constructor of `Expr.t`:
`int`, `bool`, `field`, `snapshot`, `ctx`, `arith(op)`, `cmp(op)`, `and`, `or`, `not`, `uniform`, `of_int`, `rat_arith(op)`, `rat_cmp(op)`, `round(rounding)`, `mul_div(rounding)`.

Each expression carries its scope (`candidate` or `context`). A context expression may contain no candidate feature, as OCaml's abstract `scope` type guarantees. That guarantee is what makes assumption A7 true, and S3 needs A7.

### 5.3 Policies
One node per constructor of `Policy.t`:
`id`, `then`, `filter`, `rank(keys)`, `take(k)`, `best(keys)`, `greedy_pack(cost, budget)`, `pack(resources)`, `if`, `both`, `fst`, `snd`, `guard`, `accept`, `reject(reason)`, `compute`, `aggregate(members, agg)`, `require(members, agg, cmp, threshold)`.

A key is `{direction, rational expression}`. A resource is `{name, demand, limit}`. Derived forms (`partition`, `first`) are expanded before encoding, so they have no nodes of their own.

## 6. Effects, memory and composition

### 6.1 Effects
Every feature declares its dependency class (`Feature.dependency`, ADR 0017). From these the loader can compute footprints: `R(e)`, `W(t)`, and `R(A)`, `W(A)` for components. That is all the analyses and rewrites need: non-interference, `seq_to_par`, P3, P6. A feature with `reads: anything` makes a footprint `Unbounded`, which blocks those rewrites, as in OCaml.

Rewrites are not part of the IR. A producer may apply rewrites before encoding, but only those that hold under the declared classes (RW1, RW2 in [stateful-semantics.md](../stateful-semantics.md)).

### 6.2 Memory
A schema has a stable identity: its name, plus a content hash of its declarations (Q4). Its declarations are:
- registers `{name, unit}`;
- tables `{name, unit}`, with string keys (candidate identities).

A cell is `register <schema, name>` or `entry <schema, table, key>`. That is the structured `Cell.t`, which makes a register and a table entry with the same printed name distinct (H1).

### 6.3 Transitions, stateful policies, compositions
- Transitions: `set(register, context expr)`, `set_each(table, candidate expr)`, `when(context cond, t)`, `all([t])`, `seq(t, t)`.
- A stateful policy is `{decide: policy, observe: summarizer, transition, on_event}`. The summarizer is one of `Outcome.of_set`, `of_selection`, `of_allocation`, `of_verdict`, `of_number`, by name.
- A composition is `atom | par(a, b) | seq(a, b)`.

## 7. Validation and analysis

### 7.1 Loading pipeline
1. Parse and check canonical form (IR5).
2. Resolve identities and check versions (IR6).
3. Type-check (§5.1) and unit-check (§4.2).
4. Run the checks of `Check.policy`, `Transition.check`, `Stateful.check` and `Compose.check`: non-negative `take`; nonempty packings with distinct resource names; no outcome reads in decisions; reserved namespaces; shared streams; schema conflicts.
5. Optionally, run the range analysis under the declared contracts.

### 7.2 What may be elided
A loader may remove a run-time check only if **its own** run of the analysis marks that check Impossible at that node, under contracts it enforces or trusts. This is node-specific S1 (`optI_eq`, `optB_eq`, `optQ_eq` in `formal/PolicyAlgebra/CheckElim.lean`). It is proved about the Lean model, so a loader that relies on it needs the conformance tests to tie it to that model (§10).

### 7.3 Annotations
A producer may attach, per node, the checks it found Impossible and the bit width (W1). These are **claims**. A consumer must re-derive them before relying on them, or treat them as untrusted hints (IR7). A later version could carry a checkable certificate instead (Q7).

## 8. Exact evaluation semantics

The normative semantics is the Lean model at the `semantics_version` named in the document:
- `run` (`Policy.lean`);
- `evalI`, `evalB`, `evalQ` (`Expr.lean`);
- `compute`, `mulDiv`, `computeQ`, `roundQ` (`Arith.lean`, `Rational.lean`);
- `delta` (`Transition.lean`), `stepC`, `reactC` (`Stateful.lean`);
- `uniform` (`Random.lean`).

The OCaml library is the reference implementation of the same semantics. The points an implementer most often gets wrong are listed below. Each is fixed by the model.

### 8.1 Integers and rationals
- Integers are mathematical. After each operation the exact result is range-checked against `[−2⁶³, 2⁶³ − 1]`. Division by zero is tested before overflow, and `min_int / −1` overflows.
- Rationals are kept in lowest terms with a positive denominator. Both parts are 64-bit, or the operation overflows. Comparison is exact (cross-multiplication in at least 127 bits, by law W with positive denominators).
- Rounding is `floor`, `ceil` or `half_even`. `mul_div` rounds the exact quotient of the 128-bit product, once.

### 8.2 Order of evaluation and errors
- Operands are evaluated left to right; `and`/`or` short-circuit; the first error is the result.
- Pipeline stages run left to right, candidates in collection order. Rank keys and costs are evaluated for every candidate, in order. All `pack` budgets are evaluated before any cost.
- `if_` evaluates its condition once, then one branch. `both` runs its first component, then its second.
- Error kinds: missing feature (with its identity), overflow, division by zero, invalid bound, negative cost (with candidate and cost), negative budget (with its value), conflicting write (with the cell). Message text is not normative.

### 8.3 Outcomes
These four are distinct and must stay distinct:
- **failure**: an error;
- **rejection**: a successful `Rejected` verdict, with its reason and violators;
- **empty selection**: a success with no candidates;
- **success**.

A rejection's transition still runs (P5).

### 8.4 Ranking and selection
- The order is the lexicographic order of the keys (`desc` reverses a key), then candidate identity ascending by bytes. Identities are distinct, so the order is total, and any correct sort gives the same result (R2).
- `best` is the least element under that order (R1). `take k` with `k ≥ 0` is a prefix.

### 8.5 Packing and aggregates
- `greedy_pack` and `pack` scan in ranking order. A candidate is accepted iff every cost fits what remains; otherwise the skip names the blocking resources, in resource order. A negative cost or budget is an error, not a skip.
- `sum` is a checked partial sum, left to right. `min_of` and `max_of` evaluate the context default only when there are no members.

### 8.6 Randomness
- A draw is the bit-level function of `Value.uniform` ([value.mli](../../lib/value.mli)), modelled bit for bit in `Random.lean`: FNV-1a over UTF-8 bytes, SplitMix64, rejection of `x < 2⁶⁴ mod bound`.
- The document names the algorithm in `rng`. Replacing it (for example by a keyed PRF, [randomness.md](../randomness.md) §5) is a new `rng` version and changes every known-answer vector.
- Replay is normative. Uniformity is not a conformance property.

### 8.7 Transitions and composition
- `all` evaluates every part against the same memory: evaluation errors first, then conflicts (the first conflicting cell). `seq` evaluates its second part on the memory the first proposed, and its delta overrides the first.
- `par` unions the components' deltas (a conflict is an error). `seq` runs the second component on the first's proposed memory.
- A failed step commits nothing.

## 9. Versioning

| Version | Changes when | Compatibility |
|---|---|---|
| `format_version` `MAJOR.MINOR` | MINOR: new optional fields or node kinds that old readers can reject cleanly. MAJOR: any change to an existing encoding | A reader accepts its MAJOR and any MINOR up to its own; it rejects unknown node kinds and unknown required fields (IR6) |
| `semantics_version` | any change to the normative model of §8 that changes some result | A loader refuses a semantics version it does not implement. Each version names the Lean model's commit and the conformance seeds that pin it |
| `rng` | any change to the draw | as `semantics_version` |
| schema identity | any change to a schema's declarations | A memory written under one schema identity is not read under another without an explicit migration, which is out of scope ([stateful-semantics.md](../stateful-semantics.md) §8) |

## 10. Conformance

An IR implementation is accepted when it passes the cross-language suite ([formal/conformance.md](../formal/conformance.md)), extended so that each generated case is also encoded in the IR, decoded, and evaluated by the implementation under test. The Lean model is the oracle, and the OCaml library a second one. Like today's suite, this would be a test, not a proof. A verified decoder would need a formal grammar and a proof that decoding inverts encoding (Q8).

## 11. Encoding

**Proposed:** canonical JSON.
- Object keys in a fixed order.
- Integers as decimal strings, since JSON numbers lose 64-bit precision (the conformance harness already does this).
- Strings in UTF-8, without escapes beyond what JSON requires.

A binary encoding (CBOR with canonical rules) could follow as a MINOR version with an exact mapping. The content hash is over the canonical bytes.

## 12. Open questions for the owner

1. **Q1 Encoding:** canonical JSON first, or CBOR, or an S-expression syntax?
2. **Q2 Scope of version 1:** pure policies only, or stateful policies and compositions too?
3. **Q3 References:** by declaration index or by `{namespace, name}`?
4. **Q4 Schema identity:** name plus content hash, or an explicit stable identifier chosen by the author?
5. **Q5 Strings:** require Unicode NFC for names and identities, or compare raw bytes only?
6. **Q6 Randomness:** keep FNV-1a/SplitMix64 as `rng` version 1, or switch to a keyed PRF before anything is published?
7. **Q7 Certificates:** carry checkable analysis certificates for check elimination, or only hints?
8. **Q8 Verified decoding:** specify the grammar in Lean and prove encode/decode round-trips, or rely on conformance tests?
9. **Q9 Errors:** should error *messages* become normative (for logs and audits), or only kinds and data?

## 13. Prerequisites before implementation
- Owner review of M1–M4 and of this proposal.
- Formal CI green on the reviewed commit.
- Stable schema identities (IR4), replacing the generative ids.
- A decision on Q1–Q3. The rest can follow in MINOR versions.
