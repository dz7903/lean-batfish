import experiments.fattree.runs.trial.Table

/-! Checks of the CB-graph (origin, edges, chains) and of the chunks' cover. -/

namespace FatTree.Guarded.K40

theorem reachOrigin_host : FatTree.hostOf network reachOrigin = "edge0_0" := by
  native_decide

theorem reach_graph : FatTree.ReachCB.graphChecks network reachOrigin reachTable = true := by
  native_decide

theorem reach_cover : FatTree.ReachCB.coverB reachChunks network.size = true := by
  native_decide

end FatTree.Guarded.K40
