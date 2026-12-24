import experiments.fattree.runs.trial.Table

/-! Checks of the routers 800, ..., 999 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk10 : FatTree.ReachCB.chunkB network reachTable 800 1000 = true := by
  native_decide

end FatTree.Guarded.K40
