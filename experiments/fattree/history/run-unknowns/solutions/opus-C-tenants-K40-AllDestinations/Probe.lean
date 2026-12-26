import experiments.fattree.spec.tenants.k40.Model
import LeanBatfishLib

/-! Probe: building against the 40-pod model from this folder. -/

theorem probe_size : FatTree.Tenants.K40.network.size = 2000 := by native_decide
