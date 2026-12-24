import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of all the BGP links, by the SMT solver

One condition per class of links (`link_classes`): the transfer of a route of the sender's
interface keeps it within the receiver's interface, and delivers one where the CB-graph needs
it (`Post`).
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option crush.timeout 60 in
link_classes table_vc : table unfolding [Iface, Post, Err, delivers, down, Bool.cond_true,
  Bool.cond_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, false_and, and_false,
  Route.asPath, Route.communities, Option.map_some, Option.getD_some, Option.map_none,
  Option.getD_none, containsAs_nil]

end FatTree.Irregular.K12.Proof
