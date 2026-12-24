import experiments.fattree.runs.trial.Defs

/-! # What `edge0_0` originates for the destination -/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

-- The BGP process of `edge0_0`, written out.
literal_def p12 : BgpProcess := ((network.routers[12]!).bgp).getD default

/-- **Origination at `edge0_0`**: redistributing its connected route for the destination gives
its BGP route. -/
theorem redist12 (x : Route) (hn : x.network = FatTree.dst) (hx : ConnOf x) :
    Triple (Bgp.redistribute (Staged.configAt snapshot 12) p12
      (((Staged.configAt snapshot 12).routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~").get!) .redistribute x)
      True (fun o => ∃ z, o = some z ∧ BgpOf .e00 z) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only [ConnOf] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  simp only at hn
  subst hn
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Option.map_some, Option.isSome_none, BgpOf,
    BgpWith, down, p12, Staged.configAt, FatTree.dst]

end FatTree.Irregular.K4.Trial
