import experiments.fattree.runs.trial.Defs

/-! The conditions of every link and import, proved by the solver, one per class of links. -/

namespace FatTree.Paths.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes table_ok : table unfolding [spec, ReachSpec.table, reachPre, reachPreAt, reachPost,
  reachErr, closedFacets, AllOf, I, M, Common, ClassOk]

end FatTree.Paths.K20.Sol
