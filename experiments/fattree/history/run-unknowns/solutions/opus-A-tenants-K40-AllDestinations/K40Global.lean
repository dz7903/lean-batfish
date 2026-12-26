import experiments.fattree.spec.tenants.k40.Model
import experiments.fattree.runs.trial.Gen

/-! # The global checks on the fat tree with 40 pods -/

namespace Trial.K40

theorem global : globalB FatTree.Tenants.K40.network = true := by native_decide

end Trial.K40
