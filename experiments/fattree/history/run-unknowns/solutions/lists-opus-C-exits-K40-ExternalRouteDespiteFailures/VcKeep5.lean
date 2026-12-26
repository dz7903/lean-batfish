import experiments.fattree.runs.trial.Links

/-! # Tenant 5 is kept, and the interfaces, over the down links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tKeep5T : LinkTable Lbl := table (keepLinks 5 true)
def tKeep5F : LinkTable Lbl := table (keepLinks 5 false)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

link_classes keep5T : tKeep5T unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]
link_classes keep5F : tKeep5F unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
