import experiments.fattree.runs.trial.Links

/-! # Tenant 1 is kept, and the interfaces, over the down links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tKeep1T : LinkTable Lbl := table (keepLinks 1 true)
def tKeep1F : LinkTable Lbl := table (keepLinks 1 false)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option crush.timeout 60

link_classes keep1T : tKeep1T unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]
link_classes keep1F : tKeep1F unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
