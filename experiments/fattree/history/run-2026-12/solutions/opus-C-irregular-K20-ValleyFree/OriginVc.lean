import experiments.fattree.runs.trial.Facts

/-!
# The origin's redistribution, by the solver
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- What the origin's redistribution policy gives of a non-BGP route for the destination. -/
def OriginOut (z : Route) : Prop :=
  InB .o z ∧ z.bgp.map (·.receivedFrom) = some .self

set_option maxHeartbeats 0 in
theorem origin_redistribute (p : BgpProcess) (pol : RoutingPolicy) (mech : OriginMechanism)
    (hpol : (configAt snapshot originIdx).routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false) :
    Triple (Bgp.redistribute (configAt snapshot originIdx) p pol mech x) True
      (fun o => ∀ z, o = some z → OriginOut z) (fun _ => True) := by
  simp only [originIdx, configAt, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  route_cases x
  all_goals simp only [reduceCtorEq] at hb
  simp only at hg
  subst hg
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, OriginOut, InB, NR, IfaceB, Sendable, down, Bgp.noAdvertise, Bgp.noExport]


set_option maxHeartbeats 0 in
theorem origin_redistribute_some (p : BgpProcess) (pol : RoutingPolicy) (mech : OriginMechanism)
    (hpol : (configAt snapshot originIdx).routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot originIdx) p pol mech x) True
      (fun o => ∃ z, o = some z ∧ OriginOut z) (fun _ => False) := by
  simp only [originIdx, configAt, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  route_cases x
  all_goals simp only [reduceCtorEq] at hb
  simp only at hg hp
  subst hg hp
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, OriginOut, InB, NR, IfaceB, Sendable, down, Bgp.noAdvertise, Bgp.noExport]
  all_goals simp_all

end FatTree.Irregular.K20.Proof
