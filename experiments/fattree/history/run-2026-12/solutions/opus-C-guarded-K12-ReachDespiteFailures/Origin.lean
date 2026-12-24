import experiments.fattree.runs.trial.Defs

/-!
# The origination of the destination at `edge0_0`, by the SMT solver

`edge0_0` (router 108) redistributes its connected route 10.0.0.0/24 into BGP (`network`
statement). What it originates stays within its interface, and it originates a route from its
connected route. Redistribution reads of the BGP process only its router id and its eBGP
distance.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The redistribution policy of `edge0_0`. -/
abbrev redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- Redistribution at `edge0_0` keeps routes within its interface, and gives BGP routes. -/
theorem origin_keep (p : BgpProcess) (pol : RoutingPolicy) (hid : p.routerId = ⟨2886729770⟩)
    (hadm : p.ebgpAdminCost = 20)
    (hpol : (configAt snapshot 108).routingPolicies.find? redistName = some pol) :
    ∀ x : Route, Iface .e00 x → x.network = dstP →
    Triple (Bgp.redistribute (configAt snapshot 108) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → Iface .e00 z ∧ z.bgp.isSome = true) (fun _ => True) := by
  have : pol = ((configAt snapshot 108).routingPolicies.find? redistName).get! := by rw [hpol]; rfl
  subst this
  cases p
  simp only at hid hadm
  subst hid hadm
  intro x hx hn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [Iface, Down, Exportable, Route.communities, Route.asPath, Option.map_none,
    Option.getD_none, Option.map_some, Option.getD_some, Option.isSome_some, Option.isSome_none,
    reduceCtorEq, false_implies, forall_const, Bool.false_eq_true] at hx hn ⊢
  all_goals subst hn
  all_goals route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Option.isSome_none,
    Option.isSome_some, Option.map_some, Option.getD_some, Route.communities, Route.asPath,
    Route.isBgpRoute, Iface, Down, Exportable]
  all_goals first | rfl | (add_path_facts; path_lengths; crush)

/-- Redistribution at `edge0_0` originates a route from its connected route. -/
theorem origin_deliver (p : BgpProcess) (pol : RoutingPolicy) (hid : p.routerId = ⟨2886729770⟩)
    (hadm : p.ebgpAdminCost = 20)
    (hpol : (configAt snapshot 108).routingPolicies.find? redistName = some pol) :
    ∀ x : Route, x.network = dstP → x.bgp = none → x.protocol = .connected →
    Triple (Bgp.redistribute (configAt snapshot 108) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = dstP) (fun _ => False) := by
  have : pol = ((configAt snapshot 108).routingPolicies.find? redistName).get! := by rw [hpol]; rfl
  subst this
  cases p
  simp only at hid hadm
  subst hid hadm
  intro x hn hb hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hn hb hp
  subst hn hb hp
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Option.isSome_none, Option.isSome_some]

end FatTree.Guarded.K12.Trial
