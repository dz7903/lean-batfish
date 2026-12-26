import experiments.fattree.spec.tenants.k40.Model
import experiments.fattree.runs.trial.Gen

/-! # The certificates of the destinations of pod 13 (40 pods) -/

namespace Trial.K40

theorem pod13 : ∀ x < 20, destCheck FatTree.Tenants.K40.network
    (outLinks FatTree.Tenants.K40.network) (FatTree.serverSubnet 13 x) = true := by
  native_decide

end Trial.K40
