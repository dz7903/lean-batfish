import experiments.fattree.spec.k12.Model
import experiments.fattree.spec.Properties.ValleyFree

/-!
# V. Every router reaches the destination along a valley-free path (12 pods)

The property to prove, for the fat tree with 12 pods. Its requirement is in
`experiments.fattree.spec.Properties.ValleyFree`.
-/

namespace FatTree.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init (ValleyFree.Requirement network) := by
  sorry

end FatTree.K12
