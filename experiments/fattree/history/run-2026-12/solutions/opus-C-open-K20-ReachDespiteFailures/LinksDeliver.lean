import experiments.fattree.runs.trial.Defs

/-! The verification conditions of the CB-edges: the links of the CB-edges deliver a route,
by the SMT solver (`link_classes`). -/

namespace FatTree.Open.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option crush.timeout 60 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
link_classes deliver_vc : deliverTable unfolding [IfP, Orig, Exportable, RoleP, Delivered, DOWN, Route.asPath, Route.communities, Route.isBgpRoute, Option.map_some, Option.getD_some, Option.isSome_some, Option.map_none, Option.getD_none, Option.isSome_none, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.not_false, Bool.not_true]

end FatTree.Open.K20.Sol
