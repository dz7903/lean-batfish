import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFree

/-!
# V. Every router reaches the destination along a valley-free path (20 pods, policy `irregular`)

The property to prove, for the fat tree with 20 pods under the policy `irregular`.
Its requirement is in `experiments.fattree.spec.Properties.ValleyFree`.
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) := by
  sorry

end FatTree.Irregular.K20
