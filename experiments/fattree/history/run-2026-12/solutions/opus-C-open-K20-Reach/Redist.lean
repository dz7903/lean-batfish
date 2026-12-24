import experiments.fattree.runs.trial.Facts

/-!
# `edge0_0` originates the destination

What `edge0_0`'s redistribution makes of its connected route for the destination, by the
solver (`route_vc`).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem redistE00 (p : BgpProcess) (hrid : p.routerId = ⟨2886729838⟩) (hadm : p.ebgpAdminCost = 20)
    (x : Route) (hn : x.network = dst) (hb : x.bgp = none) (hp : x.protocol = .connected)
    (hg : x.generated = false) :
    Triple (Bgp.redistribute (snapshot.configs[300]!) p
      (((snapshot.configs[300]!).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!)
        .redistribute x)
      True (fun o => ∃ z, o = some z ∧ OwnE00 z) (fun _ => False) := by
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, OwnE00, Exportable, down, hrid, hadm, hn, hb, hg,
    hp, dst]
  all_goals simp at *

end FatTree.Open.K20.Sol
