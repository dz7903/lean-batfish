import experiments.fattree.runs.trial.Interfaces

/-!
# What `edge0_0` redistributes of its connected route, by the solver
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- `edge0_0`'s redistribution policy turns its connected route into its own BGP route. -/
theorem origination_vc (p : BgpProcess) (hp1 : p.routerId = ⟨2886729838⟩) (hp2 : p.ebgpAdminCost = 20)
    (pol : RoutingPolicy)
    (hpol : (configAt snapshot 300).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hx : Connected x) :
    Triple (Bgp.redistribute (configAt snapshot 300) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ Originated z ∧ z.network = FatTree.dst) (fun _ => False) := by
  simp only [reduceClosed, Option.some.injEq] at hpol
  subst hpol
  unfold Connected at hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at h1 h2 h3 h4 h5 hn
  subst h2 hn h1 h3 h4 h5
  route_vc [Bgp.redistribute, Bgp.fromMainRib, hp1, hp2, Originated, Clean, down, Bgp.noAdvertise,
    Bgp.noExport, Option.isSome_none]

end FatTree.Guarded.K20.Trial
