import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Run

/-!
# V. Edge routers reach the destination along valley-free paths (12 pods, policy `plain`)

The proof is generic (`Trial.valley_free_of_checks`): it holds for any network that passes
the checks `Trial.allB` (with its tables of distances and tiers) and `Network.stepCheck`.
Here both checks are evaluated on the fat tree with 12 pods.
-/

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model

theorem checks_ok :
    Trial.allB network (Trial.distTab network) (Trial.Utab network (Trial.distTab network)) =
      true := by
  native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) :=
  Trial.valley_free_of_checks checks_ok stepCheck_ok

end FatTree.Plain.K12
