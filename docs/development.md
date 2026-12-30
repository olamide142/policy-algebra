# Development

## Toolchain (as used on 2026-12-30)
OCaml 5.3.0, dune 3.25.0, opam 2.6.1 (switch `hardcaml`), Alcotest 1.10.2, qcheck-core / qcheck-alcotest 0.91, ocamlformat 0.30.0.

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
dune fmt                        # ocamlformat
```

## Layout
- `lib/`: the core (`Value`, `Feature`, `Error`, `Candidate_set`, `Ranked`, `Selection`, `Allocation`, `Expr`, `Policy`, `Check`, `Eval`, `Inspect`, `Named`).
- `examples/`: two domain adapters (`Inference_requests`, `Work_allocation`), the §10.1 cases written once over abstract features (`Acceptance`), and two demo executables.
- `test/`: unit tests (primitives, feasibility, composition) and property tests (README §12.2, properties 1–4, 7–13, 15, 16).
