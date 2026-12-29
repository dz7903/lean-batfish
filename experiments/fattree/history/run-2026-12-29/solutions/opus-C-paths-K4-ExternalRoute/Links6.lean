import experiments.fattree.runs.trial.Spec

/-! # The conditions of the links and imports for class 6 of AS paths, by the solver -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option maxHeartbeats 0 in
link_classes part6_ok : part6 unfolding [part6, part, LinkTable.part, caseOf, table, spec, ReachSpec.table,
  reachPre, reachPreAt, reachPost, reachErr, Itf.I, M, ClassOnly, fabricList, extC, downC]

end FatTree.Paths.K4.Trial
