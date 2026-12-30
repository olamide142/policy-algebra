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
| component `(D, obs, T)` | `Stateful.t` (`decide`, `observe`, `transition`) | `Component` (`decide`, `decideReads`, `obs`, `tr`) | The decision is an abstract reader of snapshot and memory; `Policy.lean` gives the pure policies OCaml uses for it |
| stateful policy with event transition | `Stateful.t` with `on_event` | `Atom` (a `Component` plus `ev`) — `Stateful` | — |
| composition | `Compose.t` (`Atom`, `Par`, `Seq`) | `Comp` (`atom`, `par`, `seq`) | — |
| `par`, `seq` of components | `Compose.par`, `Compose.seq`, `step_delta` | `stepPar`, `stepSeq` (two components); `stepC` (trees) | Lean returns the pair of decisions and the delta |
| `react` | `Compose.react`, `Stateful.react_delta` | `reactC` | — |
| `non_interfering` | `Compose.non_interfering` | `NonInterferingC` (two components); `NI` (trees) | — |
| `seq_to_par` | `Compose.seq_to_par` | `seqToPar` | — |
| `of_pure` | `Stateful.of_pure` | `ofPure` | — |
| `simulate`, an epoch | `Stateful.simulate`, `step`, `react` | `runEpochs`, `Epoch` (`decide`, `event`) — `Invariants` | Lean also interleaves events; a failed epoch ends the run in both |
| memory invariant | `assume_name "memory.<schema>.<cell>"`, `Analysis.transition` | `Holds`, `Good`, `TrInv` — `Invariants` | Lean states preservation for any per-cell predicate; the OCaml walk is not modelled |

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
| `uniform` | `Value.uniform` (`splitmix64`, `fnv1a`) | in expressions, `uniform` with an abstract `Valuation.draw` and `DrawOK` assumed; the draw itself, `Random.uniform` on `UInt64` | `Random.uniform` stops after 128 rejected tries (OCaml has no bound). CT `uniform` cases compare draws bit for bit; CT `expr` cases exclude `uniform` |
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
| verdict | `Analysis.verdict` | V1 is stated on the checks directly | — |
| witness | `Analysis.witness`, `search`, `witness_lookup` | `Wit`, `ov` (a witness completed by an admissible valuation), `WitIn` — `Witness` | The search heuristic is not modelled. In OCaml unmentioned features read as missing; in Lean they come from the completing valuation (they are not read) |
| refinement order | — | `FactLe`, `EnvLe` | — |
| check elimination | `required_checks` | `elim`, `optI/B/Q` — `CheckElim` | OCaml always checks; Lean models the evaluator a backend could use |

## 4. Policies (M4)

| Document ([semantics.md](../semantics.md), [algebra-laws.md](../algebra-laws.md)) | OCaml | Lean | Difference |
|---|---|---|---|
| policy `('s, 'a, 'b) Policy.t` | GADT indexed by OCaml types | `Pol : Ty → Ty → Type` over the universe `Ty` (`set`, `ranked`, `sel`, `alloc`, `packing`, `int`, `verdict t`, `pair a b`) — `Policy` | Sets, rankings and selections are lists of candidates in Lean, distinguished by the index |
| candidate | `'c Candidate_set.entry` (`id`, `value`) with feature getters | `Cand` (`id`, `ρ : Valuation`) | A candidate valuation includes the snapshot's features |
| snapshot, context expression | `'s`, `Expr.ctx` | the valuation `σ`; context expressions are `IExpr`/`BExpr` evaluated under `σ` | That context and candidate see the same snapshot values is A7 |
| `⟦P⟧(s, x)` | `Eval.run` (`go`) | `run σ` | Error messages and the trace are not modelled |
| `filter` | `Candidate_set.filter` | `filterC` | — |
| `rank`, `best`, keys | `Ranked.rank` (`stable_sort`), `Selection.best`, `Eval.eval_keys` | `rankC` (`mergeSort` on `Lex (List ℚ × String)`), `bestC`, `evalKeys` | `Desc` negates the key in Lean and swaps the comparison in OCaml (the same order on ℚ). With distinct ids the order is total, so the sort algorithm does not matter (`r2`) |
| `take` | `Selection.take` | `takeC` | A negative count is `invalid` in Lean at run time; OCaml rejects it in `Check.policy` |
| `greedy_pack` | `Allocation.greedy_pack` | `greedyC`, `greedyScan` | — |
| `pack` | `Packing.pack`, `Eval` (budgets first) | `packC`, `packScan`, `blockingOf` | — |
| `if_`, `both`, `fst_`, `snd_` | `Eval.go` | `run` | — |
| `guard`, `accept`, `reject`, verdict | `Verdict.t` (`Accepted`, `Rejected {reason; violations}`) | `Verdict` (`accepted`, `rejected reason violations`), `Reason` (`guard`, `reject r`, `require`) | OCaml keeps a printed reason; Lean keeps which construct rejected |
| aggregates | `Eval.aggregate` (`Count`, `Sum`, `Min_or`, `Max_or`) | `aggC`, `sumC` (checked partial sums), `extremeC` | — |
| `require` | `Eval.go` | `run` | — |
| errors | `Error.t` | `PErr` (`expr`, `negBudget`, `negCost`, `invalid`) | — |
| validation | `Check.policy` | `Pol.WF` (the parts the theorems need) | Other checks (units, conflicts) are not modelled |
| policy walk | `Analysis.walk` (`env`, `cenv`, `path`) | `walk` (`env`, `cenv`, `checks`) — `PolicyAnalysis` | Lean returns a flat list of checks, not nodes, and no paths; paths matter only to the witness search |
