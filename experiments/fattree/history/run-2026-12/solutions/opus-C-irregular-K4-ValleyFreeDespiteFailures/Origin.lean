import experiments.fattree.runs.trial.Interfaces

/-!
# Redistribution at `edge0_0`, by the SMT solver

`edge0_0` originates the destination from its connected route by its BGP redistribution
policy. The originated route fits its interface, and the connected route is originated.
-/

namespace FatTree.Irregular.K4.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

/-- The name of the redistribution policy of every router. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- What `edge0_0` redistributes of a route without BGP attributes fits its interface. -/
theorem origin_keeps (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 12).routingPolicies.find? redistName = some pol)
    (x : Route) (hx : x.bgp = none) (hn : x.network = FatTree.dst) (hg : x.generated = false)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → P 12 z ∧ ∃ a, z.bgp = some a) (fun _ => True) := by
  rw [configAt_eq] at hpol
  simp only [redistName, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  subst hx; subst hn; subst hg; subst hp
  simp only [configAt_eq]
  route_vc [Bgp.redistribute, Bgp.fromMainRib, P, B, A, A0, RenderIn, strs, C, down, or_false]

/-- `edge0_0` originates its connected route to the destination. -/
theorem origin_delivers (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 12).routingPolicies.find? redistName = some pol)
    (x : Route) (hx : x.bgp = none) (hn : x.network = FatTree.dst) (hg : x.generated = false)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  rw [configAt_eq] at hpol
  simp only [redistName, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  subst hx; subst hn; subst hg; subst hp
  simp only [configAt_eq]
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Route.isBgpRoute, Option.isSome_none, Bool.false_and]

end FatTree.Irregular.K4.VF
