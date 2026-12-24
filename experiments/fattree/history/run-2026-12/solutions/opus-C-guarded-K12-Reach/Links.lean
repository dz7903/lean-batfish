import experiments.fattree.runs.trial.Table

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 0 in
link_classes table_vc : table unfolding [Pre, Post, Err, iface, Clean, Route.isBgpRoute, Option.isSome, Bool.false_and, Bool.true_and, Bool.not_eq_true', down, Route.communities, Route.asPath, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none]

end FatTree.Guarded.K12.Proof
