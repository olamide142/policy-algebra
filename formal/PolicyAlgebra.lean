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

/-!
# Policy Algebra: formal model

Machine-checked models of the semantics in `docs/`. See
`docs/formal/README.md` for the trusted base, `docs/formal/correspondence.md`
for how each definition maps to OCaml, and `docs/formal/ledger.md` for the
theorem ledger.

* M1: `Memory`, `Transition`, `TransitionLaws`, `Compose`
* M2: `Arith`, `Rational`
* M3: `Interval`, `Expr`, `Analysis`, `SoundnessLemmas`, `Soundness`, `Width`
* Counterexamples and boundary cases: `Examples`
-/
