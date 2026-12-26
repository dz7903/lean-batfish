import experiments.fattree.runs.trial.Links

/-! # Routes marked down are not sent up, part 5 of the up links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tUp5 : LinkTable Lbl := table (upSpecs.filter fun l => l.receiver % 8 == 5)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option crush.timeout 60

link_classes up5Ok : tUp5 unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
