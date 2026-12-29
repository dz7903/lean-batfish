import experiments.fattree.runs.trial.Interfaces

/-! The conditions of the links of part 1 of the table (of 4), by the SMT solver. -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

def table1 : LinkTable (ReachLabel Nat Nat) := ftablePart 4 1

set_option maxHeartbeats 0 in
set_option crush.timeout 120 in
link_classes table1_ok : table1 unfolding [table1, ftablePart, LinkTable.part, ftable, fspec,
  ReachSpec.table, reachPre, reachPreAt, reachPost, reachErr, AllOf, TierItf, ClassFacet, Ann, ClassOk,
  NoneOf, coreAses, aggrAses, edgeAses, fabricList, tierOf, downC, extC, Route.communities,
  Route.asPath, Route.isBgpRoute, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
  Option.isSome_some, Option.isSome_none, CommunitySet.contains_empty, CommunitySet.contains_mk_empty,
  Bool.true_and, Bool.false_and, Bool.not_eq_true', Nat.reduceEqDiff, Nat.reduceBEq, Nat.reduceDiv,
  Nat.reduceMod]

end FatTree.Paths.K4.Trial
