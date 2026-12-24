import experiments.fattree.runs.trial.Defs

/-!
# What `edge0_0` originates

`edge0_0` (router 108) redistributes its connected route for the destination into BGP with
its `network` statement. Its configuration and redistribution policy, written out as literals,
and the verification conditions of the redistribution, proved symbolically.
-/

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

literal_def cfgE : Configuration := snapshot.configs[108]!

set_option maxRecDepth 100000 in
literal_def polE : RoutingPolicy :=
  ((snapshot.configs[108]!).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

set_option maxRecDepth 1000000 in
theorem cfgE_eq : snapshot.configs[108]! = cfgE := by rfl

set_option maxRecDepth 100000 in
theorem polE_eq : cfgE.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some polE := by
  rfl

theorem cfgE_export : cfgE.exportBgpFromBgpRib = true := by rfl

/-- Redistribution keeps routes within `edge0_0`'s interface. -/
theorem e00_redist (p : BgpProcess) (hrid : p.routerId = ⟨2886729770⟩) (hadm : p.ebgpAdminCost = 20)
    (mech : OriginMechanism) (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hg : x.generated = false) :
    Triple (Bgp.redistribute cfgE p polE mech x) True
      (fun o => ∀ z, o = some z → P0 z ∧ ∃ a, z.bgp = some a) (fun _ => True) := by
  cases x
  simp only at hn hb hg
  subst hn hb hg
  route_vc_prepare [Bgp.redistribute, P0, polE, Bgp.fromMainRib, Option.map_some, hrid, hadm]
  all_goals add_path_facts
  all_goals path_lengths
  all_goals try simp only [CommunitySet.contains, Array.contains_empty, AsPath.render, AsPath.length,
    List.map_nil, String.intercalate_nil, Array.size_empty, reduceCtorEq, Option.isSome_none,
    Bool.false_eq_true] at *
  all_goals crush

/-- Redistribution of the connected route gives a route. -/
theorem e00_redist_some (p : BgpProcess) (hrid : p.routerId = ⟨2886729770⟩)
    (hadm : p.ebgpAdminCost = 20) (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hg : x.generated = false) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute cfgE p polE .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  cases x
  simp only at hn hb hg hp
  subst hn hb hg hp
  route_vc_prepare [Bgp.redistribute, polE, Bgp.fromMainRib, Option.map_some, hrid, hadm]
  all_goals add_path_facts
  all_goals path_lengths
  all_goals try simp only [CommunitySet.contains, Array.contains_empty, AsPath.render, AsPath.length,
    List.map_nil, String.intercalate_nil, Array.size_empty, reduceCtorEq, Option.isSome_none,
    Bool.false_eq_true] at *
  all_goals crush

end FatTree.Plain.K12.Trial
