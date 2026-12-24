import experiments.fattree.runs.trial.Defs

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 4000000
link_classes links_ok : table unfolding [table, Pre, Post, Err, Recv, Iface, Down, downC, Exportable, Route.isBgpRoute, Route.communities, Route.asPath, Option.isSome_some, Option.isSome_none, Bool.and_eq_true, Bool.not_eq_true', Bool.false_and, Bool.true_and, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, false_implies, true_implies, forall_const]

end FatTree.Guarded.K12.Trial
