import experiments.fattree.runs.trial.Table

/-! Checks of the routers 1400, ..., 1599 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk13 : FatTree.ReachCB.chunkB network reachTable 1400 1600 = true := by
  native_decide

end FatTree.Guarded.K40
