import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Final

/-!
# RF for the fat tree with 12 pods under the policy `guarded`

The proof is in `Final.lean` (see `NOTES.md`).
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  Sol.main_thm F hF hk

end FatTree.Guarded.K12
