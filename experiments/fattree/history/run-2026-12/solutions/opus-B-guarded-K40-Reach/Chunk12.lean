import experiments.fattree.runs.trial.Table

/-! Checks of the routers 1200, ..., 1399 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk12 : FatTree.ReachCB.chunkB network reachTable 1200 1400 = true := by
  native_decide

end FatTree.Guarded.K40
