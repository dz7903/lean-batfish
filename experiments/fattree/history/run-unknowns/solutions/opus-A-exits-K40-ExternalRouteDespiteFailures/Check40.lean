import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.runs.trial.Final

/-! The checks on the 40-pod fat tree, computed. -/

namespace FatTreeProof.K40

open LeanBatfish LeanBatfish.Model

theorem step_check : NF.SO.Model.Network.stepCheck FatTree.Exits.K40.network = true := by
  native_decide

theorem self_check : selfCheck FatTree.Exits.K40.network = true := by native_decide

theorem safe_check : safeCheck FatTree.Exits.K40.network = true := by native_decide

theorem live_check : liveCheck FatTree.Exits.K40.network = true := by native_decide

end FatTreeProof.K40
