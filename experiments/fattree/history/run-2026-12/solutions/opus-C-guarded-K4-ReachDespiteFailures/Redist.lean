import experiments.fattree.runs.trial.Defs

/-!
# Redistribution at `edge0_0`, by the SMT solver

`edge0_0` originates the destination by redistributing its connected route through its BGP
redistribution policy (the `network` statement). What it originates fits its interface, and
its connected route is originated.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 4000000

/-- The name of `edge0_0`'s BGP redistribution policy. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- What `edge0_0` originates for the destination fits its interface. -/
theorem redist_keep (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (snapshot.configs[12]!).routingPolicies.find? redistName = some pol)
    (x : Route) (hx : Iface .e0 x) (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (snapshot.configs[12]!) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → Iface .e0 z ∧ z.bgp.isSome = true) (fun _ => True) := by
  simp only [redistName, LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [Iface, FatTree.dst] at hx hn
  all_goals subst_vars
  all_goals route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Option.map_some, Iface, DOWN,
    Option.isSome_some, Option.isSome_none]
  all_goals (try rfl)
  all_goals (try (dsimp only; simp only [transfer_simp]))
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

/-- `edge0_0` originates its connected route to the destination. -/
theorem redist_deliver (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (snapshot.configs[12]!).routingPolicies.find? redistName = some pol)
    (x : Route) (hb : x.bgp = none) (hg : x.generated = false) (hp : x.protocol = .connected)
    (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (snapshot.configs[12]!) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  simp only [redistName, LeanBatfish.Smt.reduceClosed] at hpol
  cases hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only [FatTree.dst] at hb hg hp hn
  subst_vars
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Option.map_some, Option.isSome_none,
    exists_eq', exists_eq_left', and_true, Bool.false_eq_true]
  all_goals (try exact ⟨_, rfl, rfl⟩)
  all_goals (try rfl)
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

end FatTree.Guarded.K4.Proof
