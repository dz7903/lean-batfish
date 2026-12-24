import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Proof

/-!
# R. Every router reaches the destination (20 pods, policy `guarded`)

The proof is a converges-before graph (`FatTree.Guarded.K20.Sol.graph`, a `SystemCBGraph`):
see `Proof.lean` for the graph and `Defs.lean` for the interfaces and the link conditions, which
the SMT solver proves. `NOTES.md` explains the approach.
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Sol.reach

end FatTree.Guarded.K20
