import experiments.fattree.runs.trial.Table

/-!
# The verification conditions of all the links, by the SMT solver

`link_classes` proves the condition of every link of the network (`table`) from one condition
per class of links, each discharged by the solver.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- Every link of the network. -/
def table : LinkTable Label := tableOf fun _ => true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
link_classes tableVc : table unfolding [tableOf, Iface, Exportable, Post, Deliver, AnyEq, coreStrs,
  aggrPStrs, edgePStrs, edge0Strs, down, Route.asPath, Option.map_some, Option.getD_some,
  Option.map_none, Option.getD_none, LeanBatfish.Smt.AsPath.render_nil, Option.isSome_some,
  Option.isSome_none, Bool.false_eq_true, ite_true, ite_false, or_false]

end FatTree.Guarded.K12.Trial
