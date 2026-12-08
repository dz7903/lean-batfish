import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFree

/-!
# V. Every router reaches the destination along a valley-free path, whatever comes from outside (20 pods, policy `open`)

The property to prove, for the fat tree with 20 pods under the policy `open`.
Its requirement is in `experiments.fattree.spec.Properties.ValleyFree`.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) := by
  sorry

end FatTree.Open.K20
