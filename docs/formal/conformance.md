# Cross-language conformance tests

These tests check that the OCaml implementation computes what the Lean model's definitions compute, on seeded, generated inputs. They are **tests**, not proofs. Where they pass, a machine-checked theorem about the model carries over to the code for the inputs tried. See [README.md §1](README.md#1-what-is-verified-and-what-is-tested).

## 1. How it works

1. `test/conformance/gen.exe --seed N --count K` runs the OCaml library and writes JSON: each case's inputs and the OCaml results.
2. `formal/scripts/Conformance.lean` reads the file. It recomputes every case with the Lean definitions (`compute`, `mulDiv`, `computeQ`, `roundQ`, `evalI/B/Q`, `absI/B/Q`, `delta`, `run`, `stepC`, `reactC`, `uniform`), and compares the results as JSON values. A policy tree is read against its input type, so an ill-typed tree is unreadable rather than cast.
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
| `policy` | a random typed policy built from `filter`, `rank`, `take`, `best`, `greedy_pack`, `pack` (one or two resources), `if_`, `both`, `fst_`, `snd_`, `guard`, `accept`, `reject`, `compute`, `count`, `sum`, `min_of`, `max_of` and `require`, over up to four candidates with integer features `a`, `b` and a Boolean feature `f`, and a snapshot with an integer `s` and a Boolean `g`; any of them may be missing. Policies that `Check.policy` rejects are drawn again | the output (identities in order, allocations and packings with budgets, remaining amounts and every decision, integers, verdicts with the rejecting construct and the violators, pairs) or the error (kind, missing feature, negative budget or cost with its value and candidate) |
| `stateful` | a composition (`par`, `seq`, depth up to 2) of stateful policies. Each decides with a filter over the candidates that reads memory, observes the retained set, and has a decision transition and an event transition over registers `a`, `b`, `c` and a table `t` (`set`, `set_each`, `when`, `all`, `seq`). An initial memory (table entries possibly absent), the candidates of a step and those of an event | after the step: the decisions and the memory, or the error (kind, or the conflicting register or table entry); after the event: the memory or the error |
| `uniform` | a seed (boundary, random, small), a stream and a candidate identity (including the empty string and multi-byte UTF-8), and a bound (non-positive, small, near `2⁶²`, `max_int`, random) | `Value.uniform` bit for bit; `fnv1a` of the stream and `splitmix64` of the seed |

Boundary operands include `min_int`, `min_int + 1`, `±2³²`, `±2³¹`, `2⁶²`, `max_int − 1`, `max_int`, and small values around 0.

## 3. Results

For seeds 1–5 with `COUNT=2000`, every run has **21087 cases and 0 mismatches**. Coverage for seed 1, M1–M3 kinds (as of M3; the generator for them is unchanged):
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

Coverage for seed 1, M4 kinds:
- policies: 1297 succeed, 442 fail on a missing value, 86 on a negative budget, 61 on a negative cost, 73 overflow, 41 divide by zero. Among the successes: 210 empty outputs, 162 accepted verdicts, 131 rejected by `require`, 17 by `guard`, 50 by `reject`, and 195 allocations or packings with their decisions. Every node kind occurs (from 78 `compute` to 2002 `filter`);
- stateful compositions: 1757 of 2000 use `set_each`. Steps: 1200 succeed, 265 conflict (on each register and on each table entry), 395 fail on a missing value, 140 overflow. Events: 1297 succeed, 451 conflict;
- draws: 1772 draws and 228 non-positive bounds.

**The checker detects differences.** I corrupted one case of each kind in a generated file: a result, a rounding, a width, a status, a rational and a final memory. Every corruption but one was reported, and the run exited with status 1. The exception was a `mul_div` case whose rounding I flipped, where the division was exact, so floor and ceiling agree. For M4, a policy output, a stateful memory and a draw were each corrupted; all three were reported.

## 4. Not covered

- `Expr.uniform` inside expressions: the expression model abstracts the draw. The draw function is compared on its own (`uniform` cases).
- Statistical properties of the draw: conformance checks replay, not uniformity ([randomness.md](../randomness.md)).
- The policy analysis (`Analysis.policy`): its verdicts are tested in OCaml (AN-P, AN20) but not compared with `walk`. Boolean features are compared in evaluation (`policy` cases), not in the expression analysis.
- The analysis's verdicts, witnesses and explanations: only checks, result and width are compared, for expressions.
- `Check.policy` beyond `Pol.WF`: rejected policies are regenerated, not compared.
- Expressions over more than two integer features; policies over more than four candidates.
