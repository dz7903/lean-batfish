import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFree

/-!
# V. Edge routers reach the destination along valley-free paths (20 pods, policy `plain`)

The property to prove, for the fat tree with 20 pods under the policy `plain`.
Its requirement is in `experiments.fattree.spec.Properties.EdgeValleyFree`.
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) := by
  sorry

end FatTree.Plain.K20
