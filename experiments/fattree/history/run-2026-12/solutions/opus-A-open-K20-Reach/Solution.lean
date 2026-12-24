import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Proof

/-!
# R for the fat tree with 20 pods, policy `open`

Every router eventually selects, forever, a BGP route for the destination, and only routes
`edge0_0` originated. See `NOTES.md` for the structure of the proof.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) :=
  Trial.reach_of_facts (Trial.facts_of Trial.allB_true)

end FatTree.Open.K20
