# Development

## Toolchain (as used on 2026-12-30)
OCaml 5.3.0, dune 3.25.0, opam 2.6.1 (switch `hardcaml`), Alcotest 1.10.2, qcheck-core / qcheck-alcotest 0.91, ocamlformat 0.30.0, yojson 3.0.0 (conformance generator only, `:with-test`).

Formal verification: elan, Lean `v4.37.1` and Mathlib `v4.37.1`, pinned in `formal/` ([formal/README.md](formal/README.md)).

## Setup 
```sh
opam switch hardcaml            # or any OCaml >= 5.3 switch
opam install . --deps-only --with-test
```

## Commands
```sh
dune build                      # library, examples, tests
dune test                       # unit and property tests
QCHECK_SEED=1234 dune test --force   # replay a property-test seed (printed on every run)
dune exec examples/inference_demo.exe
dune exec examples/work_demo.exe
dune exec examples/stateful_demo.exe
dune exec bench/bench.exe       # rank+take vs best, indicative timings
dune fmt                        # ocamlformat
```

Formal verification (needs elan on `PATH`; see [formal/README.md](formal/README.md)):
```sh
make -C formal cache            # Mathlib's prebuilt files, once
make -C formal                  # build the proofs, audit axioms, scan for sorry
make -C formal conformance SEED=7 COUNT=2000   # OCaml vs Lean model, one seed
make -C formal sweep SEEDS="1 2 3 4 5"          # several seeds
```
CI runs these in a separate workflow, `.github/workflows/formal.yml`.

## Layout
See [implementation.md](implementation.md) for how the modules fit together and where each invariant is enforced.

- `lib/`: the core (`Value`, `Feature`, `Error`, `Verdict`, `Candidate_set`, `Ranked`, `Selection`, `Allocation`, `Expr`, `Policy`, `Check`, `Eval`, `Inspect`, `Proposal`, `Named`, `Rewrite`), and the state layer (`Memory`, `Outcome`, `Env`, `Transition`, `Stateful`).
- `examples/`: two domain adapters (`Inference_requests`, `Work_allocation`), the §10.1 cases written once over abstract features (`Acceptance`), stateful and arithmetic examples (`Round_robin`, `Rate_limiter`, `Token_bucket`, `Retry_backoff`, `Autoscaler`, `Cache`, `Pid`, `Quorum`, `Bandit`), and three demo executables.
- `test/`: unit tests (primitives, feasibility, composition, operators); property tests for README §12.2 properties 1–16 and the operator laws (`properties.ml`, `law_properties.ml`, `operator_laws.ml`); stateful tests and laws ST1–ST5 (`stateful_tests.ml`); arithmetic and unit laws and example laws (`arith_laws.ml`, `arith_examples.ml`); event-driven transitions and the LRU/LFU cache laws (`cache_tests.ml`); numeric decisions and the PID laws (`numeric_tests.ml`); aggregates and quorum (`aggregate_tests.ml`); explicit randomness and the bandit (`random_tests.ml`); stateful composition laws (`stateful_laws.ml`); feature contracts (`contract_tests.ml`); multi-resource packing (`packing_tests.ml`); semantic hardening (`hardening_tests.ml`); exact arithmetic (`rational_tests.ml`); range analysis (`analysis_tests.ml`); the experimental pipeline prototype (`pipeline_sketch.ml`); counterexamples for property 17 (`counterexamples.ml`); and `compile_fail/`, policies that must not type-check (run by `dune test`). `test/conformance/gen.ml` is not part of `dune test`: it writes cases for the Lean conformance checker. When adding a `lib/` module, add its `.cmi` to the compile-fail rule in `test/dune`.
- `bench/`: a small benchmark.
- `formal/`: the Lean 4 model and proofs (`PolicyAlgebra/`), the axiom audit and the conformance checker (`scripts/`). Lake builds it, and dune never touches it.
- `docs/`: implementation guide, semantics, stateful semantics, randomness, pipelines (experimental), feature contracts, multi-resource allocation, laws, feasibility, generality benchmark, review notes, extension guide, example outputs (`examples.md`), ADRs, and `formal/` (verification: README, ledger, correspondence, conformance).
