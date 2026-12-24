import experiments.fattree.runs.trial.Defs

/-!
# The origination of the destination at `edge0_0`, by the SMT solver

`edge0_0` (configuration 108) redistributes its main RIB into BGP through its redistribution
policy (the policy of its `network` statements). What it originates for the destination stays
within its interface, and its connected route for the destination is originated.
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The name of `edge0_0`'s redistribution policy. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

set_option maxHeartbeats 0 in
/-- What `edge0_0` originates from a route of its interface stays within it. -/
theorem origin_keeps (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 108).routingPolicies.find? redistName = some pol)
    (x : Route) (hx : Iface .E00 x) (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (configAt snapshot 108) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → Iface .E00 z ∧ z.bgp.isSome = true) (fun _ => True) := by
  simp only [redistName, reduceClosed, Option.some.injEq] at hpol
  subst hpol
  simp only [Iface] at hx ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Route.asPath, Route.communities,
    Option.isSome_some, Option.map_some, Option.getD_some]
  all_goals try (simp only [Option.isSome_some]; done)
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

set_option maxHeartbeats 0 in
/-- `edge0_0` originates its connected route for the destination. -/
theorem origin_delivers (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 108).routingPolicies.find? redistName = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hp : x.protocol = .connected)
    (hb : x.bgp = none) (hg : x.generated = false) :
    Triple (Bgp.redistribute (configAt snapshot 108) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  simp only [redistName, reduceClosed, Option.some.injEq] at hpol
  subst hpol
  rcases x with ⟨network, nextHop, protocol, admin, metric, tag, nonRouting, nonForwarding,
    recursive, spl, bgp, omt, ospf, generated, isisAttach⟩
  simp only at hn hp hb hg
  subst hn hp hb hg
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Route.asPath, Route.communities,
    Option.isSome_some, Option.map_some, Option.getD_some, Option.isSome_none]
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

end FatTree.Irregular.K12.Proof
