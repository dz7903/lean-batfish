import experiments.fattree.runs.trial.Spec

/-! The conditions on the links, by the solver, in the cases `(3, 1, s)`. -/

namespace Company.Policies.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def table_3_1_1 : LinkTable (ReachLabel Itf Case) := (specOf [(3, 1, 1)]).table network

link_classes table_3_1_1_ok : table_3_1_1 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

def table_3_1_2 : LinkTable (ReachLabel Itf Case) := (specOf [(3, 1, 2)]).table network

link_classes table_3_1_2_ok : table_3_1_2 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

def table_3_1_3 : LinkTable (ReachLabel Itf Case) := (specOf [(3, 1, 3)]).table network

link_classes table_3_1_3_ok : table_3_1_3 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

end Company.Policies.K4.Sol
