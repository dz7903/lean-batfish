import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Proof

/-!
# R. Every router reaches the destination (20 pods, policy `irregular`)

The network passes the checks of `Trial.checksWith` (computed by `native_decide`), and
`Trial.reach_of_checks` proves the property of any network that does.
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

theorem checks : Trial.allChecks network = true := by native_decide

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Trial.reach_of_checks (A := Trial.closure network) checks

end FatTree.Irregular.K20
