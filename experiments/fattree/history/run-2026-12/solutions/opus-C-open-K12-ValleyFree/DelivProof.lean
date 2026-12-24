import experiments.fattree.runs.trial.Links

/-! # The links of the CB-graph deliver: `delivTable`'s conditions, by the solver -/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000 in
set_option crush.timeout 60 in
link_classes delivOk : delivTable unfolding [IfaceSem, down, Route.asPath, Route.communities,
  Option.map_some, Option.getD_some, List.mem_cons, List.mem_nil_iff, or_false]

end FatTree.Open.K12.Trial
