import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOrigin

/-!
# R. Every router reaches the destination, whatever comes from outside (4 pods, policy `open`)

The property to prove, for the fat tree with 4 pods under the policy `open`.
Its requirement is in `experiments.fattree.spec.Properties.ReachOrigin`.
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) := by
  sorry

end FatTree.Open.K4
