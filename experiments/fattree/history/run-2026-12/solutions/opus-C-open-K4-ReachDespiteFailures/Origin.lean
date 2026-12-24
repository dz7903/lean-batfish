import experiments.fattree.runs.trial.Defs
/-!
# Origination at `edge0_0`

`edge0_0`'s configuration and its redistribution policy (which carries the `network`
statements); `route_vc` runs the policy on a symbolic route. The BGP process enters through
the two numbers redistribution reads of it.
-/
namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

def cfg12 : Configuration := Staged.configAt snapshot 12
def pol12 : RoutingPolicy :=
  (cfg12.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

/-- What `edge0_0` originates for the destination is one of its own BGP routes. -/
theorem orig12_keep (p : BgpProcess) (hr : p.routerId = ⟨2886729734⟩) (ha : p.ebgpAdminCost = 20)
    (x : Route) (_hx : x.network = dst) :
    Triple (Bgp.redistribute cfg12 p pol12 .redistribute x) True
      (fun o => ∀ z, o = some z → Pb12 z) (fun _ => True) := by
  route_vc [Bgp.redistribute, cfg12, hr, ha, pol12, Bgp.fromMainRib, Pb12, RfSelf, NoAdv,
    Route.asPath, Route.communities, Option.map_some, Option.getD_some, render_empty,
    contains_empty]

/-- `edge0_0` originates a route from its connected route to the destination. -/
theorem orig12_deliver (p : BgpProcess) (hr : p.routerId = ⟨2886729734⟩)
    (ha : p.ebgpAdminCost = 20) (x : Route) (hx : x.network = dst) (hb : x.bgp = none)
    (hg : x.generated = false) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute cfg12 p pol12 .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = dst) (fun _ => False) := by
  obtain ⟨net, _, proto, _, _, _, _, _, _, _, bgp, _, _, gen, _⟩ := x
  simp only at hx hb hg hp
  subst hx hb hg hp
  route_vc [Bgp.redistribute, cfg12, hr, ha, pol12, Bgp.fromMainRib, Route.isBgpRoute,
    Option.isSome_none]

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model

theorem cfg12_eq : cfg12 = Staged.configAt snapshot 12 := by rfl

theorem pol12_eq : cfg12.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol12 := by
  rfl

end FatTree.Open.K4.Proof
