import experiments.fattree.runs.trial.Table

/-! Checks of the routers 640, ..., 719 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk8 : FatTree.ReachCB.chunkB network reachTable 640 720 = true := by
  native_decide

end FatTree.Guarded.K40
