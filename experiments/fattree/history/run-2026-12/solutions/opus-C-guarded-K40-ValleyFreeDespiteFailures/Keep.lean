import experiments.fattree.runs.trial.Defs

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option crush.timeout 120
set_option trace.smt.classes true in
link_classes keep_vc : keepTable unfolding [Pre, P, PostP, DOWN, Advertisable, Route.isBgpRoute, Route.asPath,
  Route.communities, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
  Bool.not_eq_true', Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and]

end VF40
