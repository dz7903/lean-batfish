import experiments.fattree.runs.trial.Defs

/-!
# What `edge0_0` originates for the destination

Its redistribution policy (the `network` statement) turns its connected route into a BGP route
with the empty AS path, which its interface allows (`orig_e00`), and it does turn it into a
route (`orig_e00_some`). Proved by the solver (`route_vc`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The name of `edge0_0`'s redistribution policy. -/
def polNameE00 : String := "~BGP_REDISTRIBUTION_POLICY:default~"

set_option maxHeartbeats 4000000 in
theorem orig_e00 (p : BgpProcess) (hid : p.routerId = ⟨2886729838⟩) (hadm : p.ebgpAdminCost = 20)
    (pol : RoutingPolicy)
    (hpol : (configAt snapshot 300).routingPolicies.find? polNameE00 = some pol)
    (x : Route) (hx : x.bgp = none) (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (configAt snapshot 300) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → IfaceB .e00 z) (fun _ => True) := by
  simp only [polNameE00, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx hn
  subst hx hn
  route_vc [Bgp.redistribute, Bgp.fromMainRib, IfaceB, hid, hadm, AsPath.length]

set_option maxHeartbeats 4000000 in
theorem orig_e00_some (p : BgpProcess) (hid : p.routerId = ⟨2886729838⟩)
    (hadm : p.ebgpAdminCost = 20) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 300).routingPolicies.find? polNameE00 = some pol)
    (x : Route) (hx : x.bgp = none) (hn : x.network = FatTree.dst)
    (hc : x.protocol = .connected) (hg : x.generated = false) :
    Triple (Bgp.redistribute (configAt snapshot 300) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  simp only [polNameE00, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx hn hc hg
  subst hx hn hc hg
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, hid, hadm]
  all_goals (try simp only [Option.isSome_none, Bool.false_eq_true] at *)
  all_goals (try simp_all)
  all_goals crush

end FatTree.Plain.K20.Sol
