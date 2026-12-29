import experiments.fattree.runs.trial.Spec

namespace FatTree.Paths.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
link_classes table_ok : table unfolding [table, spec, ReachSpec.table, reachPre, reachPreAt, reachPost,
  reachErr, closedFacets, AllOf, I, M, Marks, Only, Shape, blk1, blk2, blk3, blk4]

end FatTree.Paths.K4.Sol
