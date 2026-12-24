import experiments.fattree.runs.trial.Defs

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option maxHeartbeats 4000000 in
set_option crush.timeout 60 in
set_option smt.classes.ids false in
link_classes table_vc : table unfolding [Pre, Post, Err, P, S, Learned, Short, Local]

end FatTree.Plain.K4.Trial

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- `edge0_0`'s redistribution policy, which its `network` statements compile to. -/
def pol12 : RoutingPolicy :=
  ((configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

set_option maxHeartbeats 4000000 in
/-- `edge0_0` originates its own route from its connected route. -/
theorem orig12 (p : BgpProcess) (x : Route) (hb : x.bgp = none) (hg : x.generated = false)
    (hp : x.protocol = .connected) (hn : x.network = dst) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol12 .redistribute x) True
      (fun o => ∃ z, o = some z ∧ Local z) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, xb, _, _, _, _⟩ := x
  simp only at hb hg hp hn
  subst hb hg hp hn
  simp only [Local, configAt_eq, pol12]
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Option.isSome]

end FatTree.Plain.K4.Trial
