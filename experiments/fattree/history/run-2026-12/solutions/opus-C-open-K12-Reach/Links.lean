import experiments.fattree.runs.trial.Defs

/-! # The verification conditions of the links, by the SMT solver -/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option crush.timeout 60 in
set_option maxHeartbeats 4000000 in
link_classes linksOk : table unfolding [Iface, Exportable, down, Post, Route.asPath, Route.communities, Option.isSome_none, Option.isSome_some, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, true_implies, imp_false, not_true_eq_false]

end FatTree.Open.K12.Trial
