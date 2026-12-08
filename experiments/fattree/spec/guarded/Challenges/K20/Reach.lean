import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.Reach

/-!
# R. Every router reaches the destination (20 pods, policy `guarded`)

The property to prove, for the fat tree with 20 pods under the policy `guarded`.
Its requirement is in `experiments.fattree.spec.Properties.Reach`.
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  sorry

end FatTree.Guarded.K20
