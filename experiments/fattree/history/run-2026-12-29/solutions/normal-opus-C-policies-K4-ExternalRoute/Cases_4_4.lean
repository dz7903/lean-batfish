import experiments.fattree.runs.trial.Spec

/-! The conditions on the links, by the solver, in the cases `(4, 4, s)`. -/

namespace Company.Policies.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def table_4_4_1 : LinkTable (ReachLabel Itf Case) := (specOf [(4, 4, 1)]).table network

link_classes table_4_4_1_ok : table_4_4_1 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

def table_4_4_2 : LinkTable (ReachLabel Itf Case) := (specOf [(4, 4, 2)]).table network

link_classes table_4_4_2_ok : table_4_4_2 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

def table_4_4_3 : LinkTable (ReachLabel Itf Case) := (specOf [(4, 4, 3)]).table network

link_classes table_4_4_3_ok : table_4_4_3 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

end Company.Policies.K4.Sol
