import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.runs.trial.Gen

/-! # The global checks on the fat tree with 20 pods -/

namespace Trial.K20

theorem global : globalB FatTree.Tenants.K20.network = true := by native_decide

end Trial.K20
