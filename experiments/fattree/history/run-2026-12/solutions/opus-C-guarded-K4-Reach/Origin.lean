import experiments.fattree.runs.trial.Facts

/-!
# The redistribution of `edge0_0`'s network statement, by the solver
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

set_option maxHeartbeats 4000000 in
/-- Redistributing a route for the destination without BGP attributes gives a route of
`edge0_0`'s BGP interface. -/
theorem redist_vc (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : NameMap.find? (snapshot.configs[12]!).routingPolicies redistName = some pol)
    (x : Route) (hn : x.network = dstP) (hb : x.bgp = none) (hg : x.generated = false)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (snapshot.configs[12]!) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ JE00 z) (fun _ => False) := by
  simp only [redistName, LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hn hb hg hp
  subst hn hb hg hp
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Route.isBgpRoute, Option.isSome_none,
    Option.map_some, Bool.false_and, JE00, Sendable, down, dstP]

end FatTree.Guarded.K4.Proof

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

set_option maxHeartbeats 4000000 in
/-- Whatever redistributing a route for the destination without BGP attributes gives is of
`edge0_0`'s BGP interface. -/
theorem redist_keep (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : NameMap.find? (snapshot.configs[12]!).routingPolicies redistName = some pol)
    (x : Route) (hn : x.network = dstP) (hb : x.bgp = none) (hg : x.generated = false) :
    Triple (Bgp.redistribute (snapshot.configs[12]!) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → JE00 z) (fun _ => True) := by
  simp only [redistName, LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hn hb hg
  subst hn hb hg
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Route.isBgpRoute, Option.isSome_none,
    Option.map_some, Bool.false_and, JE00, Sendable, down, dstP]

end FatTree.Guarded.K4.Proof
