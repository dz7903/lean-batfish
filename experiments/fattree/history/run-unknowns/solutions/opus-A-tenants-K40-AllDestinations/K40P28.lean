import experiments.fattree.spec.tenants.k40.Model
import experiments.fattree.runs.trial.Gen

/-! # The certificates of the destinations of pod 28 (40 pods) -/

namespace Trial.K40

theorem pod28 : ∀ x < 20, destCheck FatTree.Tenants.K40.network
    (outLinks FatTree.Tenants.K40.network) (FatTree.serverSubnet 28 x) = true := by
  native_decide

end Trial.K40
