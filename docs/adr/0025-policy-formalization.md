# ADR 0025 — Policies, policy analysis and stateful laws in Lean (M4)

Status: accepted (2026-12-31)

## Context
M1–M3 (ADR 0024) were accepted as completed formal-model milestones, subject to CI reproduction and their documented assumptions. The owner asked for M4 before the portable IR. M4 covers:
- the typed policy syntax and its executable semantics;
- the pure laws, and P1, P2 and P4–P7;
- policy-level analysis soundness (S3) and witness correctness (V2);
- memory invariants across epochs;
- a node-specific S1 that would let a compiler remove individual checks;
- a stronger `Analysis.update`;
- wider conformance tests, including bit-exact replay of the random draw;
- a separate proposal for the portable IR, without implementing it.

## Decision
1. **Policies are an inductive family** `Pol : Ty → Ty → Type` over a small universe of the library's collection types (`Policy.lean`). `run` follows `Eval.go`'s evaluation order, so the first error is the same. Candidates are an identity and a valuation; context expressions are evaluated under the snapshot's valuation.
2. **Outcomes stay distinct.** Evaluation failure (`PErr`), rejection (`Verdict.rejected`, a success), empty selection (a success with no candidates) and success are separate in the model, and theorems pin each distinction (`reject_succeeds`, `guard_empty`, `best_empty`, `take_empty`, `cands_rejected`, `run_error_isEval`).
3. **The analysis keeps two environments.** Formalizing S3 found that the OCaml walk analysed context expressions under the environment refined by earlier filters. That is unsound (counterexample C18): `filter (cap ≤ 10) >>> compute (cap + (max_int − 10))` was Proven safe and overflows on an input no candidate passes. `Analysis.walk` now threads a candidate environment, refined by filters, and a context environment, refined only by `if_` conditions. Every context site (budgets, limits, `compute`, `if_` conditions, `min_of`/`max_of` defaults, `require` thresholds) is analysed under the latter. Refining the candidate environment by an `if_` condition needs a new assumption, **A7**: the condition has the same value under a candidate as under the snapshot. AN20 tests the fix exhaustively over a grid.
4. **`update` carries its invariant.** `Analysis.update` makes a point unreachable only if the range is empty *and* the value cannot be missing. The Lean lemma `inEnv_update` has no side condition; callers no longer rely on an undocumented discipline.
5. **Node-specific S1** is stated over an evaluator that skips exactly the checks marked Impossible at their own node (`CheckElim.lean`). It equals the checked evaluator on `γ(E)`.
6. **V2** is stated for any witness that passes the re-evaluation `search` performs, with values in an environment below `top_env`. That every environment of the analysis is below `top_env` is proved (`assume_le`, `walk_le`). The search heuristic is not modelled and is not claimed complete.
7. **Stateful composition is a tree** (`Comp`: `atom`, `par`, `seq`) of atoms with a decision transition and an event transition (`Stateful.lean`). P1, P2, P4–P7, and P3 for trees, are proved under A1, A2 and `EntryLoc`.
8. **Memory invariants are per-cell predicates** (`Invariants.lean`). Preservation across epochs needs: the initial memory satisfies the invariant; each write site writes a value in range whenever the memory it reads satisfies it. Relational invariants are outside the theorem, with a checked counterexample.
9. **The draw is modelled bit for bit** (`Random.lean`, `UInt64`), compared with OCaml by conformance, and proved to meet the range contract that the expression model assumes (`DrawOK`). Replay is tested; uniformity is a separate, statistical argument and is not claimed by the tests.
10. **Conformance** gains policy cases, stateful compositions with tables and events, and draw cases. Policies that `Check.policy` rejects are drawn again: the static check is not modelled beyond `Pol.WF`.

## Consequences
- The OCaml analysis changed (two environments, `update`). Some verdicts that were Proven safe are now Inconclusive, among them C18's. That is the soundness fix. A context site's path still records earlier filters, so for C18-like policies the witness search cannot find the failing input: the verdict is Inconclusive rather than Proven unsafe. That costs precision, not soundness.
- No OCaml evaluation semantics changed. The public API is unchanged.
- Every M4 theorem is about the Lean model. It holds for the OCaml code only as far as the conformance tests show agreement.
- What remains unformalized: W1 for policies; the witness search; the OCaml transition walk's threading of facts (`Analysis.transition`); R1–R5, H1–H9 and C12–C15; explanations and messages.
- The portable IR stays on hold. Its proposal is [proposals/portable-ir.md](../proposals/portable-ir.md).
