import experiments.fattree.runs.trial.Links

/-! # Tenant 6 is kept, and the interfaces, over the down links (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tKeep6T : LinkTable Lbl := table (keepLinks 6 true)
def tKeep6F : LinkTable Lbl := table (keepLinks 6 false)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

link_classes keep6T : tKeep6T unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]
link_classes keep6F : tKeep6F unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
