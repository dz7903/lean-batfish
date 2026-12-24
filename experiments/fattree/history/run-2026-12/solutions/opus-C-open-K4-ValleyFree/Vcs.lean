import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of `edge0_0`'s origination, by the solver

`edge0_0` originates the destination by redistributing its connected route into BGP
(`network 10.0.0.0 mask 255.255.255.0`, through Batfish's redistribution policy).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- `edge0_0`'s redistribution policy. -/
def redistPol : RoutingPolicy :=
  ((configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

set_option maxHeartbeats 0 in
/-- What `edge0_0` originates from a main-RIB route for the destination without BGP attributes
is in its interface. -/
theorem orig_keep (p : BgpProcess) (x : Route) (h1 : x.bgp = none) (h2 : x.generated = false)
    (h3 : x.metric = 0) (h4 : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (configAt snapshot 12) p redistPol .redistribute x) True
      (fun o => ∀ z, o = some z → Bmk (iface 12) z) (fun _ => True) := by
  unfold redistPol
  route_cases x
  · simp only at h1 h2 h3 h4
    subst h2 h3 h4
    route_vc [Bgp.redistribute, Bgp.fromMainRib, Bmk, InS, iface, Option.isSome]
  · simp at h1

set_option maxHeartbeats 0 in
/-- `edge0_0` originates a route of its interface from its connected route for the
destination. -/
theorem orig_deliver (p : BgpProcess) (x : Route) (h1 : x.bgp = none) (h2 : x.generated = false)
    (h3 : x.metric = 0) (h4 : x.network = FatTree.dst) (h5 : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 12) p redistPol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ Bmk (iface 12) z) (fun _ => False) := by
  unfold redistPol
  route_cases x
  · simp only at h1 h2 h3 h4 h5
    subst h2 h3 h4 h5
    route_vc [Bgp.redistribute, Bgp.fromMainRib, Bmk, InS, iface, Option.isSome]
  · simp at h1

end FatTree.Open.K4.Sol
