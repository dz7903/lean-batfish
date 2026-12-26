import experiments.fattree.runs.trial.Links

/-! # The down links deliver the routes of their tenants, part 7 (solver, by classes) -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

def tDeliver7 : LinkTable Lbl := table (deliverLinks.filter fun l => l.receiver % 8 == 7)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option crush.timeout 60

link_classes deliver7Ok : tDeliver7 unfolding [table, Pre, Post, Err, Base, AttrsOk, TenantIs, NoneOf, tenC, extC, downC]

end FatTree.Exits.K40.Trial
