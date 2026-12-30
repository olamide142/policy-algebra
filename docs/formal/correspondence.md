# Correspondence: documents, OCaml, Lean

How each concept in the specifications maps to the OCaml implementation and to the Lean model, and where they differ. The Lean column names `formal/PolicyAlgebra/<File>.lean`. Each Lean module's header also names the OCaml files it models.

## 1. Memory and transitions (M1)

| Document ([stateful-semantics.md](../stateful-semantics.md)) | OCaml | Lean | Difference |
|---|---|---|---|
| memory `m`, observed through cells | adapter type `'m`; `Memory.register`, `Memory.table` (`get`/`set`, `find`/`set_entry`) | type `M` with a `Lens M Cell V` (`get`, `set`) — `Memory` | One lens for all cells. OCaml's `find` returns an option; instantiate `V` with an option type to model absence |
| lens laws (A1) | `Audit.lenses` (tested) | `LensLaws` — hypothesis | — |
| cell, location | `Cell.t`, `Cell.location`, `Cell.location_of` | abstract `Cell`, `Loc` with decidable equality; `Sys.loc` | Cell identity is structural in OCaml (`Cell.equal`); Lean uses `DecidableEq` |
| table entry `t[x]` | `Memory.entry_cell t key` | `Sys.entry T k`, with `Sys.EntryLoc` | — |
| delta `δ` | `'m Transition.delta` (cells, closures, write order) | `Delta Cell V := List (Cell × V)` | OCaml keeps a closure per write: `fun m -> set m cell v`. Lean keeps `(cell, v)` |
| `⊎` (union) | `Transition.union` | `Delta.union` (`Except Cell`) | The first conflicting cell is reported in both |
| `▷` (override) | `Transition.override` (internal) | `Delta.override` | — |
| `m ⊕ δ` | `Transition.commit` | `Delta.apply` | — |
| footprint `R(e)`, `W(t)` | `Cell.footprint` (`Within`, `Unbounded`), `Transition.reads`, `writes` | `FP` (`within`, `unbounded`), `reads`, `writes` | Lean lists may repeat locations; OCaml sorts and deduplicates |
| right-hand side or condition | `Expr.ctx` over `Env.t` | `Reader` (a function of `Env` plus its footprint) | Expressions are abstracted; A2 is `Reader.Sound` |
| `set`, `set_each`, `when_`, `all`, `seq` | `Transition.t` | `Tr` (`set`, `setEach`, `when`, `all`, `seq`) | — |
| `⟦t⟧(e)` | `Transition.delta` | `delta` | Errors: OCaml `Error.t`; Lean `TErr` (`eval`, `conflict`). In `all`, evaluation errors come before conflicts in both |
| component `(D, obs, T)` | `Stateful.t` (`decide`, `observe`, `transition`) | `Component` (`decide`, `decideReads`, `obs`, `tr`) | The event transition (`react`) is not modelled separately |
| `par`, `seq` of components | `Compose.par`, `Compose.seq` | `stepPar`, `stepSeq` | Lean returns the pair of decisions and the delta |
| `non_interfering` | `Compose.non_interfering` | `NonInterferingC` | — |

## 2. Arithmetic (M2)

| Document ([exact-arithmetic.md](../exact-arithmetic.md)) | OCaml | Lean | Difference |
|---|---|---|---|
| 64-bit integer | `int64` | `ℤ` with `Fits` (`[minI, maxI]`) | OCaml computes with wrapping operations and explicit tests; Lean computes exactly and then checks (`fit`). Agreement: CT and OCaml tests |
| `add`, `sub`, `mul`, `div_floor`, `div_ceil`, `min`, `max` | `Value.checked_*`, `floor_div`, `ceil_div`; `Expr.compute` | `Arith`, `compute` | Lean names the failure (`overflow`, `divZero`). OCaml's `Value` returns `None`, and `Expr` turns it into `Overflow` or `Division_by_zero` |
| rounding `Floor`, `Ceil`, `Half_even` | `Value.rounding`, `Wide.div_round` | `Rounding`, `roundQ` (on ℚ) | `Wide.div_round` rounds magnitudes; `roundQ` uses `⌊q⌋`, `⌈q⌉`. Same function: CT `round` cases |
| `mul_div r a b c` | `Value.mul_div` (128-bit product) | `mulDiv` | — |
| `Wide` (128-bit) | `lib/wide.ml` | not modelled; its range is the subject of law W | — |
| rational | `Value.Q.t` (lowest terms, positive denominator) | Mathlib `ℚ` (same invariant) with `FitsQ` | — |
| `Q.add`, …, `Q.div`, `min`, `max` | `Value.Q`, `Expr.compute_rat` | `RatOp`, `computeQ`, `lowest` | Division by a zero rational is tested first in both |
| `Q.compare` | cross-multiplication in `Wide` | the order of ℚ; `q3_lt` | — |
| `Q.round` | `Value.Q.round` | `roundQ` | — |

## 3. Expressions and analysis (M3)

| Document ([analysis.md](../analysis.md)) | OCaml | Lean | Difference |
|---|---|---|---|
| expression syntax | GADT `('s, 'c, 'a) Expr.t` | mutual `IExpr`, `BExpr`, `QExpr` — `Expr` | Split by result type. `Field`, `Snapshot` and `Ctx` all become `feat` by feature name; scope does not change values |
| `ratio a b` | `Rat_arith (Rdiv, Of_int a, Of_int b)` | `.arith .div (.ofInt a) (.ofInt b)` | — |
| `uniform` | `Value.uniform` (`splitmix64`, `fnv1a`) | `uniform` with an abstract `Valuation.draw`; `DrawOK` assumed | The hash is not modelled. CT excludes `uniform` |
| valuation | feature getters, or a `lookup` (`Expr.eval_with`) | `Valuation` (`int`, `bool`, `draw`) | Feature identity is name plus type (`Key`) |
| `⟦e⟧ρ` | `Expr.eval_in` / `eval_with` | `evalI`, `evalB`, `evalQ` | Left before right, short-circuit `and`/`or`, first error wins: encoded in the definitions, checked by CT |
| error | `Error.t` | `Err` (`missing f`, `overflow`, `divZero`, `invalidBound`) | Lean drops the message text and the expression |
| interval | `Interval.t` (endpoints `Wide.t`) | `Ival` (`bot`, `I lo hi` over ℤ) — `Interval` | — |
| fact, environment | `Analysis.fact`, `env` (`Unreachable` or a map) | `Fact`, `AEnv := Option (Key → Fact)` | `none` is `Unreachable`; the map is total with `Contract.fact none` as default |
| contract as assumption | `Analysis.of_registry`, `assume_feature` | `Contract`, `Contract.fact`, `topEnv` | Lean contracts carry range and missingness only |
| `γ(E)` | — | `InEnv`, `FactOK` | — |
| `Adm(A)` | — | `Admissible` | — |
| `⟦e⟧♯E` | `Analysis.abs` and helpers | `absI`, `absB`, `absQ` — `Analysis` | OCaml returns a node list; Lean returns one flat list of checks in the same order (CT compares them), plus the value and the width |
| check, status | `Analysis.check`, `status` | `Check`, `Status` | Lean drops the reason strings |
| `assume` | `Analysis.assume` | `assume`, `refineLeaf`, `present` | — |
| node width, report width | `node.width`, `intermediate_width`, `report.width` | `Out.width` (the maximum over the subtree) | — |
| verdict | `Analysis.verdict` | V1 is stated on the checks directly | The witness search (V2) is not modelled |
| policy walk | `Analysis.policy` | — | M4 |
