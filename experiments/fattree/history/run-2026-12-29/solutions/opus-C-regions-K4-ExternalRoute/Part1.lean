import experiments.fattree.runs.trial.Part0

/-! The solver's conditions on the links into routers `i` with `i % 4 = 1`. -/

namespace Company.Regions.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

def table1 : LinkTable (ReachLabel Itf Nat) := (spec.table network).part fun l => l.receiver % 4 == 1

set_option maxRecDepth 200000 in
set_option crush.timeout 20 in
set_option smt.solve.slots 12 in
link_classes table1_ok : table1 unfolding [LinkTable.part, spec, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, AllOf, I, M, J, Cls, pathRe, aboveRe, Route.isBgpRoute, Option.isSome_none,
  Option.isSome_some, Bool.false_and, Bool.true_and, cExt, cDown, cNoExport, cNoAdv, Nat.reduceBEq,
  Nat.reduceBNe, bne_self_eq_false, Route.asPath, Route.communities, Option.map_some, Option.getD_some,
  Option.map_none, Option.getD_none, ownList]

end Company.Regions.K4.Sol
