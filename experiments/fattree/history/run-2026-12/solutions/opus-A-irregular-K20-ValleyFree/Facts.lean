import experiments.fattree.runs.trial.Defs

/-! Facts about the network, by evaluation. -/

namespace FatTree.Irregular.K20.Sol

theorem f_index : c_index network = true := by native_decide
theorem f_misc : c_misc network = true := by native_decide
theorem f_simple : c_simple network = true := by native_decide
theorem f_base : c_base network = true := by native_decide
theorem f_origin : c_origin network = true := by native_decide
theorem f_sel : c_sel network = true := by native_decide
theorem f_par : c_par network = true := by native_decide
theorem f_vf : c_vf network = true := by native_decide
theorem f_blockD : c_blockD network = true := by native_decide
theorem f_step : LeanBatfish.Model.Network.stepCheck network = true := by native_decide

end FatTree.Irregular.K20.Sol
