import experiments.fattree.runs.trial.Table

/-! Checks of the routers 240, ..., 319 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk3 : FatTree.ReachCB.chunkB network reachTable 240 320 = true := by
  native_decide

end FatTree.Guarded.K40
