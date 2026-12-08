import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.Reach

/-!
# R. Every router reaches the destination (12 pods, policy `guarded`)

The property to prove, for the fat tree with 12 pods under the policy `guarded`.
Its requirement is in `experiments.fattree.spec.Properties.Reach`.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  sorry

end FatTree.Guarded.K12
