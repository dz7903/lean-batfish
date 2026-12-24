import experiments.fattree.runs.trial.Table

/-! Checks of the routers 1800, ..., 1999 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk15 : FatTree.ReachCB.chunkB network reachTable 1800 2000 = true := by
  native_decide

end FatTree.Guarded.K40
