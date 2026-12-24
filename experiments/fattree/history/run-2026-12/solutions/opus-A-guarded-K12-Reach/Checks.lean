import experiments.fattree.runs.trial.Defs

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model FatTree

theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem structB_ok : structB network = true := by native_decide
theorem blockB_ok : blockB network Uc = true := by native_decide
theorem fwdB_ok : fwdB network = true := by native_decide
theorem treeB_ok : treeB network Uc rootC parC lvlC = true := by native_decide
theorem keyB_ok : keyB network Uc rootC = true := by native_decide
theorem rootB_ok : rootB network Uc rootC = true := by native_decide

end FatTree.Guarded.K12.Proof
