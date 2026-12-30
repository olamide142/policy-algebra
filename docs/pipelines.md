# Typed stateful pipelines (investigation)

Status: **experimental** ([ADR 0021](adr/0021-typed-pipelines.md)). The prototype is test code, `test/pipeline_sketch.ml`, not library API. `Compose` remains the composition semantics.

## Why look at this

`Compose.seq a b` gives both components the same candidates and pairs their outputs. Many real flows instead feed one stage's output to the next. For example:
- an admission policy selects requests, and a packer allocates resources among the selected ones;
- a rate limiter gates, and a scheduler orders what passed.

Today that is expressed inside one pure policy with `>>>`, or outside the algebra in adapter code. Neither covers stages that each have their own memory and transitions.

## The prototype

```ocaml
type ('s, 'm, 'i, 'o) stage = {
  run : 's -> 'm -> 'i -> ('o * 'm Transition.delta, Error.t) result;
}
val ( >>> )    : ('s,'m,'i,'x) stage -> ('s,'m,'x,'o) stage -> ('s,'m,'i,'o) stage
val arr        : ('i -> 'o) -> ('s,'m,'i,'o) stage
val of_stateful: ('s,'m,'c,'b) Stateful.checked -> ('s,'m,'c Candidate_set.t,'b) stage
val both_seq   : ('s,'m,'i,'a) stage -> ('s,'m,'i,'b) stage -> ('s,'m,'i,'a * 'b) stage
```

In `a >>> b`, `b` receives `a`'s output and reads memory `m ⊕ δ_a`; the delta is `δ_a ▷ δ_b`. This is `Transition.seq` lifted to stages, with data flowing alongside.

| # | Law | Evidence |
|---|---|---|
| PL1 | `(a >>> b) >>> c ≡ a >>> (b >>> c)`, errors included | Proof sketch (as T2: D2 and D5, with the data threaded through); Test |
| PL2 | `arr id` is a unit; `arr f >>> arr g ≡ arr (g ∘ f)` | Proof (definitions); Test |
| PL3 | `both_seq (of_stateful a) (of_stateful b) ≡ Compose.seq a b` | Proof (definitions coincide); Test |

PL3 is the important one: the existing semantics is a special case. A move to pipelines could therefore extend `Compose` without replacing it.

These are the laws of a category, and with `first` they would be those of an arrow (Hughes). Stateful stream functions and Mealy machines are the closest known models.

## Open questions, before anything moves into the library
1. **Validation.** A stage built from arbitrary OCaml (`arr f`) has no footprint, no units and no stream list. Either stages carry the same static information as `Stateful.t` (footprints, output units, streams), and `check` composes it, or `arr` is restricted to a small typed vocabulary.
2. **Parallel stages.** `a *** b` over a pair input, with `⊎` on deltas: the conflict semantics carries over, but the non-interference laws (P3) need footprints on stages.
3. **Events.** How `react` threads through a pipeline: per stage, or once for the whole pipeline.
4. **Atomicity across stages.** Today one step proposes one delta. A pipeline proposes `δ_a ▷ δ_b`. If the caller commits stage by stage instead, P-laws no longer apply.
5. **Units on data edges.** `arr f` can relabel a number exactly like `obs` can (A5). Typed edges, such as values tagged with a measure, would make the ADR 0018 checks reach across stages.

**Recommendation.** Keep pipelines experimental until (1) and (4) are answered, because both affect what a compiler could assume. Then add a `Pipeline` module whose stages are built only from checked stateful policies and a small set of typed adapters, with `Compose` re-expressed through it (PL3).
