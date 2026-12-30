# Cross-language conformance tests

These tests check that the OCaml implementation computes what the Lean model's definitions compute, on seeded, generated inputs. They are **tests**, not proofs. Where they pass, a machine-checked theorem about the model carries over to the code for the inputs tried. See [README.md §1](README.md#1-what-is-verified-and-what-is-tested).

## 1. How it works

1. `test/conformance/gen.exe --seed N --count K` runs the OCaml library and writes JSON: each case's inputs and the OCaml results.
2. `formal/scripts/Conformance.lean` reads the file. It recomputes every case with the Lean definitions (`compute`, `mulDiv`, `computeQ`, `roundQ`, `evalI/B/Q`, `absI/B/Q`, `delta`), and compares the results as JSON values.
3. The checker prints the first mismatches and exits with status 1 if any case differs or cannot be read.

```sh
make -C formal conformance SEED=7 COUNT=2000      # one seed
make -C formal sweep SEEDS="1 2 3 4 5" COUNT=2000  # several
```

**Reproducibility.** The generator seeds `Random.State.make [| seed |]` and uses nothing else, so the same seed and count give byte-identical output. Cases are written under `formal/.lake/conformance/`, which is not tracked.

**Dependency.** The generator uses `yojson`, declared `:with-test` in `dune-project` and linked only by `test/conformance/dune`. The core library does not depend on it. The Lean side uses core `Lean.Json`.

## 2. Case kinds

| Kind | Inputs | Compared |
|---|---|---|
| `arith` | an operation and two operands: every pair of 21 boundary values for each of 7 operations (3087 cases), then random ones | result or failure kind (`overflow`, `div_zero`) |
| `muldiv` | rounding and three operands | result or failure kind |
| `rat` | operation and two reduced rationals | result (numerator, denominator) or failure kind; `compare`; that the inputs are in lowest terms |
| `round` | a rational | `round` with each of the three roundings |
| `expr` | an integer, Boolean or rational expression over features `a`, `b`; a fact for each (range, may be missing); a valuation the facts admit | evaluation result or error (with the missing feature's name); the analysis's checks in order (kind and status), result interval and width |
| `trans` | a transition over registers `a`, `b`, `c` (`set`, `when`, `all`, `seq`, right-hand sides with checked `+` and a feature that is always missing), and an initial memory | the memory afterwards, or the error (failure kind, or the conflicting register) |

Boundary operands include `min_int`, `min_int + 1`, `±2³²`, `±2³¹`, `2⁶²`, `max_int − 1`, `max_int`, and small values around 0.

## 3. Results

For seeds 1–5 with `COUNT=2000`, every run has **15087 cases and 0 mismatches**. Coverage for seed 1:
- analysis checks of every status:
  - overflow: Impossible 10367, Possible 2493, Certain 55;
  - division by zero: Impossible 3959, Possible 3933, Certain 78;
  - missing: Impossible 9808, Possible 6456;
- 55 unreachable (`bot`) results;
- evaluation errors of every kind, for all three expression types;
- transitions:
  - 1429 succeed;
  - 48 conflict, on each register;
  - 488 fail on a missing value;
  - 35 overflow.

**The checker detects differences.** I corrupted one case of each kind in a generated file: a result, a rounding, a width, a status, a rational and a final memory. Every corruption but one was reported, and the run exited with status 1. The exception was a `mul_div` case whose rounding I flipped, where the division was exact, so floor and ceiling agree.

## 4. Not covered

- `Expr.uniform`: the Lean model abstracts the draw.
- Boolean features, tables and `set_each`, and outcomes with selected candidates.
- Policies, rankings, packing and aggregates (M4).
- The analysis's verdicts, witnesses and explanations: only checks, result and width are compared.
- Expressions over more than two features.
