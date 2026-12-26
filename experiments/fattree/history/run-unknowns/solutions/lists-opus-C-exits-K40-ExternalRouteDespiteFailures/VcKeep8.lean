import experiments.fattree.runs.trial.Links

/-! # Tenant 8 is kept, and the interfaces, over the down links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tKeep8T : LinkTable Lbl := table (keepLinks 8 true)
def tKeep8F : LinkTable Lbl := table (keepLinks 8 false)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option crush.timeout 60

link_classes keep8T : tKeep8T unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]
link_classes keep8F : tKeep8F unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
