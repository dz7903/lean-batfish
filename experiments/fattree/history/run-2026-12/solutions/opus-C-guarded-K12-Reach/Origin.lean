import experiments.fattree.runs.trial.Table

/-!
# The origination of the destination at `edge0_0`

`edge0_0` originates the destination by redistribution from its main RIB (its `network`
statement). Two conditions, proved by the solver for any BGP process of the router: what it
redistributes of a route of its interface stays in its interface, and it redistributes its
connected route for the destination.
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

/-- The index of `edge0_0`. -/
def e00 : Nat := 108

/-- The name of `edge0_0`'s redistribution policy. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- `edge0_0`'s redistribution policy. -/
def pol00 : RoutingPolicy := ((configAt snapshot e00).routingPolicies.find? redistName).get!

set_option maxHeartbeats 0 in
theorem e00_keep (p : BgpProcess) (x : Route) (hn : x.network = FatTree.dst) (hx : iface .e00 x) :
    Triple (Bgp.redistribute (configAt snapshot e00) p pol00 .redistribute x) True
      (fun o => ∀ z, o = some z → iface .e00 z ∧ z.isBgpRoute = true) (fun _ => True) := by
  simp only [iface, Clean, down, Route.communities, Route.asPath, Route.isBgpRoute] at hx ⊢
  route_vc_prepare [Bgp.redistribute, e00, pol00, redistName, Bgp.fromMainRib, hn]
  all_goals try simp only [Option.isSome_some]
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

set_option maxHeartbeats 0 in
theorem e00_origin (p : BgpProcess) (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot e00) p pol00 .redistribute x) True
      (fun o => ∃ z, o = some z) (fun _ => False) := by
  route_vc [Bgp.redistribute, e00, pol00, redistName, Bgp.fromMainRib, hn, hb, hp, FatTree.dst,
    Option.isSome_none, Bool.false_and, exists_eq']

end FatTree.Guarded.K12.Proof
