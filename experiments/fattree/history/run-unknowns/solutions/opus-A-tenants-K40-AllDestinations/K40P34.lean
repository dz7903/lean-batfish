import experiments.fattree.spec.tenants.k40.Model
import experiments.fattree.runs.trial.Gen

/-! # The certificates of the destinations of pod 34 (40 pods) -/

namespace Trial.K40

theorem pod34 : ∀ x < 20, destCheck FatTree.Tenants.K40.network
    (outLinks FatTree.Tenants.K40.network) (FatTree.serverSubnet 34 x) = true := by
  native_decide

end Trial.K40
