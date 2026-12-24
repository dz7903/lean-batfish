import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Main

/-!
# RF for the fat tree with 20 pods, policy `guarded`

See `NOTES.md`. `Main.main` proves the property for any network that passes the checks
(`Checks.allChecksN`), and `allChecks_ok` evaluates them on this one.
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  Trial.main network Trial.allChecks_ok F hF (by omega)

end FatTree.Guarded.K20
