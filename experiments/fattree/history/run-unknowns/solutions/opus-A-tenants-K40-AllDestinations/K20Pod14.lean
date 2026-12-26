import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.runs.trial.Gen

/-! # The certificates of the destinations of pod 14 (20 pods) -/

namespace Trial.K20

theorem pod14 : ∀ x < 10, destCheck FatTree.Tenants.K20.network
    (outLinks FatTree.Tenants.K20.network) (FatTree.serverSubnet 14 x) = true := by native_decide

end Trial.K20
