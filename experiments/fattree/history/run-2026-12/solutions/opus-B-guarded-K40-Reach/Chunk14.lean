import experiments.fattree.runs.trial.Table

/-! Checks of the routers 1600, ..., 1799 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk14 : FatTree.ReachCB.chunkB network reachTable 1600 1800 = true := by
  native_decide

end FatTree.Guarded.K40
