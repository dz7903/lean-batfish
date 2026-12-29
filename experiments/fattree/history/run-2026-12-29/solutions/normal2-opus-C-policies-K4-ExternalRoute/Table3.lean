import experiments.fattree.runs.trial.Iface

/-! The conditions of the links into the routers `i` with `i % 4 = 3`, proved by the solver. -/

namespace Company.Policies.K4.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

def table3 : LinkTable (ReachLabel Nat (Nat × Nat × Nat)) := table.part fun l => l.receiver % 4 == 3

set_option maxRecDepth 200000 in
link_classes table3_ok : table3 unfolding [table3, LinkTable.part, table, spec, ReachSpec.table, reachPre,
  reachPreAt, reachPost, reachErr, closedFacets, AllOf, I, J, M, pathRe, outsideRe, gwAsRe, hubAsRe, distAsRe,
  InDest, destBlock, destLengths, externalTag, downTag, serviceTag]

end Company.Policies.K4.Trial
