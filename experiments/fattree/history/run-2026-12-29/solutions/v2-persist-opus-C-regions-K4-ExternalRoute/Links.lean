import experiments.fattree.runs.trial.Spec

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option maxHeartbeats 0
set_option maxRecDepth 100000

link_classes table_ok : table unfolding [spec, ReachSpec.table, reachPre, reachPreAt, reachPost,
  reachErr, closedFacets, AllOf, I, M, Cls, pathOf, ownList]

end Company.Regions.K4.Trial
