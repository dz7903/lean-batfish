import experiments.fattree.runs.trial.Iface
import LeanBatfishLib.Smt.Vc

namespace FatTree.Guarded.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 0

/-- `edge0_0`'s redistribution keeps its non-BGP routes for the destination within its
interface, and redistributes its connected route. -/
theorem redist_e00 (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 300).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hx : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false)
    (hm : x.metric = 0) :
    Triple (Bgp.redistribute (configAt snapshot 300) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → PB .e00 z) (fun _ => True) := by
  simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  route_vc [Bgp.redistribute, Bgp.fromMainRib, PB, NoStop, DOWN]

theorem dst_eq : FatTree.dst = ⟨⟨167772160⟩, 24⟩ := by decide

/-- `edge0_0` redistributes its connected route for the destination. -/
theorem redist_e00_del (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 300).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hx : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false)
    (hm : x.metric = 0) (hpr : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 300) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ PB .e00 z) (fun _ => False) := by
  simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  rw [dst_eq] at hx
  cases x
  simp only at hx hb hg hm hpr
  subst hx hb hg hm hpr
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, PB, NoStop, DOWN]
  all_goals first | (simp at *; done) | crush

end FatTree.Guarded.K20.Sol
