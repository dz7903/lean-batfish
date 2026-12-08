import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOrigin

/-!
# R. Every router reaches the destination, whatever comes from outside (20 pods, policy `open`)

The property to prove, for the fat tree with 20 pods under the policy `open`.
Its requirement is in `experiments.fattree.spec.Properties.ReachOrigin`.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) := by
  sorry

end FatTree.Open.K20
