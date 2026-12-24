import experiments.fattree.runs.trial.Ifc
import experiments.fattree.spec.guarded.k40.Model

/-!
# The verification conditions of the links of the fat tree with 40 pods

Both link tables (`fitsTable`, `deliverTable`), proved by classes of links with the SMT solver
(`link_classes`).
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree.Trial

/-- Every link keeps routes to the destination within the interfaces. -/
def fitsT := fitsTable network
/-- The links of the chains deliver a route to the destination. -/
def deliverT := deliverTable network

set_option maxHeartbeats 0 in
link_classes fitsT_ok : fitsT unfolding [fitsTable, deliverTable, PreF, Iface, NoStop, DOWN, Route.isBgpRoute, Route.asPath, Route.communities, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_some, Option.isSome_none, Option.isNone_some, Option.isNone_none, Bool.true_and, Bool.false_and, Bool.not_eq_true', Bool.and_eq_true]

set_option maxHeartbeats 0 in
link_classes deliverT_ok : deliverT unfolding [fitsTable, deliverTable, PreF, Iface, NoStop, DOWN, Route.isBgpRoute, Route.asPath, Route.communities, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_some, Option.isSome_none, Option.isNone_some, Option.isNone_none, Bool.true_and, Bool.false_and, Bool.not_eq_true', Bool.and_eq_true]

end FatTree.Guarded.K40
