import experiments.fattree.spec.k12.Model
import experiments.fattree.spec.Properties.Reach

/-!
# R. Every router reaches the destination (12 pods)

The property to prove, for the fat tree with 12 pods. Its requirement is in
`experiments.fattree.spec.Properties.Reach`.
-/

namespace FatTree.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init (Reach.Requirement network) := by
  sorry

end FatTree.K12
