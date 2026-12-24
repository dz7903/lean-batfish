import experiments.fattree.runs.trial.Table

/-! Checks of the routers 1000, ..., 1199 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk11 : FatTree.ReachCB.chunkB network reachTable 1000 1200 = true := by
  native_decide

end FatTree.Guarded.K40
