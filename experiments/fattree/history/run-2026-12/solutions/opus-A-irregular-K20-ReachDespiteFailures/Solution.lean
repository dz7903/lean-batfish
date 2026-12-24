import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Main

/-!
# RF. Every edge router reaches the destination when links fail (20 pods, policy `irregular`)

See `NOTES.md` for the approach: `Main.lean` proves the theorem from checks that
`Facts.lean` evaluates.
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  Sol.main Sol.allB_true Sol.e00_lt F hF hk

end FatTree.Irregular.K20
