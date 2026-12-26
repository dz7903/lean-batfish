import experiments.fattree.runs.trial.Links

/-! # Tenant 2 is kept, and the interfaces, over the down links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tKeep2T : LinkTable Lbl := table (keepLinks 2 true)
def tKeep2F : LinkTable Lbl := table (keepLinks 2 false)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

link_classes keep2T : tKeep2T unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]
link_classes keep2F : tKeep2F unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
