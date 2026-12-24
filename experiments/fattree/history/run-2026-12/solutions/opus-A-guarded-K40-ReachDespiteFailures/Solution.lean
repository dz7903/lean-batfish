import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Main

/-!
# RF for the fat tree with 40 pods, policy `guarded`

The proof is `Trial.main` (see `Main.lean` and `NOTES.md`), from the computed checks
`Trial.allChecks`, evaluated here.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

theorem allChecks_ok : Trial.allChecks = true := by native_decide

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  Trial.main allChecks_ok F hF hk

end FatTree.Guarded.K40
