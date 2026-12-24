import experiments.fattree.runs.trial.Table

/-! Checks of the routers 560, ..., 639 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk7 : FatTree.ReachCB.chunkB network reachTable 560 640 = true := by
  native_decide

end FatTree.Guarded.K40
