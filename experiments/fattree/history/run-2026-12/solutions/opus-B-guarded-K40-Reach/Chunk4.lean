import experiments.fattree.runs.trial.Table

/-! Checks of the routers 320, ..., 399 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk4 : FatTree.ReachCB.chunkB network reachTable 320 400 = true := by
  native_decide

end FatTree.Guarded.K40
