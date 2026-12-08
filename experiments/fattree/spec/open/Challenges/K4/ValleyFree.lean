import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFree

/-!
# V. Every router reaches the destination along a valley-free path, whatever comes from outside (4 pods, policy `open`)

The property to prove, for the fat tree with 4 pods under the policy `open`.
Its requirement is in `experiments.fattree.spec.Properties.ValleyFree`.
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) := by
  sorry

end FatTree.Open.K4
