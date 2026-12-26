import experiments.fattree.runs.trial.Links

/-! # Tenant 7 is kept, and the interfaces, over the down links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tKeep7T : LinkTable Lbl := table (keepLinks 7 true)
def tKeep7F : LinkTable Lbl := table (keepLinks 7 false)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option crush.timeout 60

link_classes keep7T : tKeep7T unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]
link_classes keep7F : tKeep7F unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
