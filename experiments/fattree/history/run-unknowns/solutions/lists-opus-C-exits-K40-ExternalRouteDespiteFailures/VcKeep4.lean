import experiments.fattree.runs.trial.Links

/-! # Tenant 4 is kept, and the interfaces, over the down links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tKeep4T : LinkTable Lbl := table (keepLinks 4 true)
def tKeep4F : LinkTable Lbl := table (keepLinks 4 false)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option crush.timeout 60

link_classes keep4T : tKeep4T unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]
link_classes keep4F : tKeep4F unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
