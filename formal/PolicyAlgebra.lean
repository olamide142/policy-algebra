import PolicyAlgebra.Arith
import PolicyAlgebra.Rational
import PolicyAlgebra.Memory
import PolicyAlgebra.Transition
import PolicyAlgebra.TransitionLaws
import PolicyAlgebra.Compose
import PolicyAlgebra.Interval
import PolicyAlgebra.Expr
import PolicyAlgebra.Analysis
import PolicyAlgebra.SoundnessLemmas
import PolicyAlgebra.Soundness
import PolicyAlgebra.Width
import PolicyAlgebra.Examples
import PolicyAlgebra.Policy
import PolicyAlgebra.PolicyLaws
import PolicyAlgebra.PolicyAnalysis
import PolicyAlgebra.CheckElim
import PolicyAlgebra.Witness
import PolicyAlgebra.Stateful
import PolicyAlgebra.Invariants
import PolicyAlgebra.Random

/-!
# Policy Algebra: formal model

Machine-checked models of the semantics in `docs/`. See
`docs/formal/README.md` for the trusted base, `docs/formal/correspondence.md`
for how each definition maps to OCaml, and `docs/formal/ledger.md` for the
theorem ledger.

* M1: `Memory`, `Transition`, `TransitionLaws`, `Compose`
* M2: `Arith`, `Rational`
* M3: `Interval`, `Expr`, `Analysis`, `SoundnessLemmas`, `Soundness`, `Width`
* M4: `Policy`, `PolicyLaws` (pure laws), `PolicyAnalysis` (S3, C18),
  `CheckElim` (node-specific S1), `Witness` (V2), `Random` (the draw, bit
  for bit), `Stateful` (P1, P2,
  P4–P7), `Invariants` (memory invariants across epochs)
* Counterexamples and boundary cases: `Examples` (M1–M3), and the C18 and
  relational-invariant counterexamples in `PolicyAnalysis` and `Invariants`
-/
