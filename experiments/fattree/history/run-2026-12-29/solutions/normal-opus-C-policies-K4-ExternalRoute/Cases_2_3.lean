import experiments.fattree.runs.trial.Spec

/-! The conditions on the links, by the solver, in the cases `(2, 3, s)`. -/

namespace Company.Policies.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def table_2_3_1 : LinkTable (ReachLabel Itf Case) := (specOf [(2, 3, 1)]).table network

link_classes table_2_3_1_ok : table_2_3_1 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

def table_2_3_2 : LinkTable (ReachLabel Itf Case) := (specOf [(2, 3, 2)]).table network

link_classes table_2_3_2_ok : table_2_3_2 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

def table_2_3_3 : LinkTable (ReachLabel Itf Case) := (specOf [(2, 3, 3)]).table network

link_classes table_2_3_3_ok : table_2_3_3 unfolding [specOf, ReachSpec.table, reachPre, reachPreAt,
  reachPost, reachErr, closedFacets, AllOf, I, M, InDestR, ClassR, ServiceR, pathRe, destBlock, destLengths,
  communitiesOf]

end Company.Policies.K4.Sol
