import experiments.fattree.runs.trial.Table

/-! Checks of the routers 160, ..., 239 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk2 : FatTree.ReachCB.chunkB network reachTable 160 240 = true := by
  native_decide

end FatTree.Guarded.K40
