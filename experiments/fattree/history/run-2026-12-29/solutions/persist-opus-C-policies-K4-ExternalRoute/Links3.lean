import experiments.fattree.runs.trial.Spec

/-!
# The conditions of the links into the routers `i` with `i % 4 = 3`, by the solver
-/

namespace Company.Policies.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def table3 : LinkTable (ReachLabel Nat Case) := table.part fun l => l.receiver % 4 == 3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
link_classes table3_ok : table3 unfolding [table3, LinkTable.part, table, spec, ReachSpec.table, reachPre,
  reachPreAt, reachPost, reachErr, closedFacets, AllOf, Itf, Facet, AnnIn, Ann, pathRe, gwAs, hubAs, distAs,
  wanPath, classRegex, serviceTag, InDestR, destBlock, destLengths, communitiesOf, downTag, externalTag, tierOf]

end Company.Policies.K4.Trial
