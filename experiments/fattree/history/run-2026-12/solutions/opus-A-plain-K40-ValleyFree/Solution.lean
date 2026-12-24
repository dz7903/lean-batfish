import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Facts

/-!
# V. Edge routers reach the destination along valley-free paths (40 pods, policy `plain`)

The generic argument is in `Main.lean` (`FatTree.VF.eventually_valleyFree`), for any network
passing the boolean check of `Checks.lean`; here the check is evaluated on the 40-pod network.
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model

theorem check_ok : FatTree.VF.check network = true := by native_decide

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) :=
  FatTree.VF.eventually_valleyFree (FatTree.VF.facts_of check_ok)

end FatTree.Plain.K40
