import experiments.fattree.runs.trial.Defs

/-!
# What `edge0_0` originates for `dst`, by the SMT solver

`edge0_0` (router 108, configuration 108 of the snapshot) redistributes its connected route
for `dst` into BGP (`network 10.0.0.0 mask 255.255.255.0`). Two conditions on its literal
configuration and BGP process, about a symbolic route:

* `origKeep`: what redistribution makes of a route of its interface is in its interface;
* `origDeliver`: redistribution of a connected route for `dst` gives a route for `dst`.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

/-- The configuration of `edge0_0`. -/
def c0 : Configuration := snapshot.configs[108]!

/-- The BGP process of `edge0_0`. -/
def p0 : BgpProcess := ((snapshot.configs[108]!.vrfs[0]!).2.bgpProcess).get!

set_option maxHeartbeats 4000000 in
theorem origKeep (name : Option String) (mech : OriginMechanism)
    (hmem : (name, mech) ∈ bgpOrigination c0 p0) (pol : RoutingPolicy)
    (hpol : name.bind c0.routingPolicies.find? = some pol) (x : Route) (hx : Iface .e00 x)
    (hn : x.network = dst) :
    Triple (Bgp.redistribute c0 p0 pol mech x) True
      (fun o => ∀ z, o = some z → Iface .e00 z ∧ z.bgp.isSome = true) (fun _ => True) := by
  simp only [bgpOrigination, c0, p0, LeanBatfish.Smt.reduceClosed, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, Prod.mk.injEq, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp only [c0, Option.bind_some, Option.bind_none, LeanBatfish.Smt.reduceClosed,
    Option.some.injEq, reduceCtorEq] at hpol
  all_goals subst hpol
  all_goals obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  all_goals rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [Iface, Exportable, down, Route.asPath, Route.communities, Option.map_some,
    Option.getD_some, Option.map_none, Option.getD_none, Option.isSome_some, Option.isSome_none]
    at hx hn ⊢
  all_goals route_vc_prepare [Bgp.redistribute, Route.isBgpRoute, Bgp.fromMainRib, Option.map_some,
    Option.getD_some, Option.map_none, Option.getD_none, Option.isSome_some, Option.isSome_none, c0, p0]
  all_goals try simp only [Option.isSome_some, Option.isSome_none, Bool.true_eq_false,
    Bool.false_eq_true, false_implies, implies_true, true_implies, imp_false] at *
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

set_option maxHeartbeats 4000000 in
theorem origDeliver (mech : OriginMechanism) (pol : RoutingPolicy)
    (hpol : (p0.redistributionPolicy).bind c0.routingPolicies.find? = some pol) (x : Route)
    (hb : x.bgp = none) (hg : x.generated = false) (hc : x.protocol = .connected)
    (hn : x.network = dst) :
    Triple (Bgp.redistribute c0 p0 pol mech x) True
      (fun o => ∃ z, o = some z ∧ z.network = dst) (fun _ => False) := by
  simp only [c0, p0, Option.bind_some, Option.bind_none, LeanBatfish.Smt.reduceClosed,
    Option.some.injEq, reduceCtorEq] at hpol
  subst hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hb hg hc hn
  subst hb hg hc hn
  route_vc [Bgp.redistribute, Route.isBgpRoute, Bgp.fromMainRib, Option.map_some,
    Option.getD_some, Option.map_none, Option.getD_none, Option.isSome_some, Option.isSome_none, c0, p0]

end FatTree.Open.K12.Trial
