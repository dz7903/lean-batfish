import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.Reach

/-!
# R. Every router reaches the destination (12 pods, policy `irregular`)

The property to prove, for the fat tree with 12 pods under the policy `irregular`.
Its requirement is in `experiments.fattree.spec.Properties.Reach`.
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  sorry

end FatTree.Irregular.K12
