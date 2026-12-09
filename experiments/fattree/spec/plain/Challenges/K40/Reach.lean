import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.Reach

/-!
# R. Every router reaches the destination (40 pods, policy `plain`)

The property to prove, for the fat tree with 40 pods under the policy `plain`.
Its requirement is in `experiments.fattree.spec.Properties.Reach`.
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  sorry

end FatTree.Plain.K40
