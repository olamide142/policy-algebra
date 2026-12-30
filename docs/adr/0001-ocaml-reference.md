# ADR 0001 — OCaml as the reference implementation

Status: accepted (2026-12-30)

## Context
README §2 recommends OCaml for the typed algebra and reference interpreter, with Rust deferred until a stable policy IR exists.

## Decision
- OCaml 5.3.0, dune 3.25 (project declares `lang dune 3.11`), opam 2.6.1. Built in the existing `hardcaml` opam switch so that later Hardcaml experiments share a toolchain.
- The core library (`lib/`) depends on the OCaml standard library only.
- Test-only dependencies: Alcotest 1.10.2, qcheck-core 0.91, qcheck-alcotest 0.91. Formatter: ocamlformat 0.30.0 (dev setup only). Declared in `dune-project`; `policy_algebra.opam` is generated from it.
- No license selected yet (owner decision pending).

## Consequences
The core has no third-party runtime dependency. A separate project-local opam switch was considered (more isolated, slower to set up) and not chosen; it remains available if the shared switch causes version conflicts.
