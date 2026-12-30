# ADR 0017 — Sound dependency and effect classification of features

Status: accepted (2026-12-30)

## Context
Read sets were computed from feature namespaces, and rewrites assumed pure getters. A getter is arbitrary OCaml. A getter over the stateful environment can read `env.memory` directly, under any name, and any getter can have effects. Analyses built on names were therefore unsound: they could let `seq` be replaced by `par` when the second component in fact read the first's writes (H5). Fusion could reorder an effectful getter's calls (C15).

## Decision
1. **Every feature carries a classification** `{ purity; reads }`:
   - `purity`: `Pure` or `Unknown_effects`;
   - `reads`: `Anything`, `Domain`, `Memory location` or `Outcome field`.
2. **The default is conservative.** `Feature.candidate` and `Feature.snapshot` give `Unknown_effects` and `Anything` unless the adapter declares `~purity:Pure`. `Feature.contramap` (arbitrary `f`) resets the classification to unknown.
3. **Library features are classified exactly.**
   - `Env.lift` reads `Domain` and keeps purity.
   - `Env.register` and `Env.table` read one `Memory` location.
   - Outcome features read one `Outcome` field.
   - `Feature.Unsafe.classify` is the only other way to assert a class; its caller takes the obligation.
4. **Footprints.** `Env.footprint` maps classifications to `Cell.footprint`: `Unbounded` as soon as one feature may read `Anything`. `Transition.reads`, `Stateful.reads` and `Compose.reads` use it. `disjoint` is false for `Unbounded`, so **unknown dependencies make components interfering**.
5. **Rewrites are gated by what they preserve.**
   - A rewrite that preserves the exact read trace is sound for every getter (RW1, test H9).
   - One that reorders reads (`fuse_filters`) requires every fused feature to be `Pure`.
   - The new `Compose.seq_to_par` (law P7) requires `non_interfering`, and so is blocked by unbounded footprints.
6. **Reserved namespaces.** `memory` and `outcome` may be used only by library-classified features (`Reserved_namespace`). Analyses no longer look at namespaces at all.

## Consequences
- **Soundness, by kind of evidence:**
  - with the default classification: proof (Lemma L1 in [stateful-semantics.md](../stateful-semantics.md));
  - for library features: by construction and test H8;
  - for adapter-declared `Pure` and `Feature.Unsafe`: an external contract (A2), which `Audit` can detect violations of but not prove.
- Test fixtures declare `~purity:Pure` where rewrites are tested. Adapters that do not declare purity lose filter fusion, and nothing else.
- `Stateful.of_pure` now maps features through `Env.lift` (`Policy.map_features`), so embedded pure policies keep footprint `∅` (P4).
