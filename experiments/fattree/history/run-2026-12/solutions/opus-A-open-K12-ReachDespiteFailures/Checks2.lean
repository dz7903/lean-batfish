import experiments.fattree.runs.trial.Edges

namespace FatTree.Open.K12.Sol

open LeanBatfish LeanBatfish.Model

theorem chk_o : oIdx < network.size := by native_decide

theorem chk_origin_router : originB network U oIdx = true := by native_decide

theorem chk_noself : noSelfB network = true := by native_decide

theorem chk_edges : edgeOk network U oIdx pathsOf = true := by native_decide

end FatTree.Open.K12.Sol
