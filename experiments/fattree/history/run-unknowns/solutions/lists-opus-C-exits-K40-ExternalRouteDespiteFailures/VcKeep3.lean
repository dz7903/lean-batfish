import experiments.fattree.runs.trial.Links

/-! # Tenant 3 is kept, and the interfaces, over the down links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tKeep3T : LinkTable Lbl := table (keepLinks 3 true)
def tKeep3F : LinkTable Lbl := table (keepLinks 3 false)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

link_classes keep3T : tKeep3T unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]
link_classes keep3F : tKeep3F unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
