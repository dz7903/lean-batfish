import experiments.fattree.runs.trial.Iface

/-! # Origination at `edge0_0`, by the SMT solver -/

namespace FatTree.Guarded.K4.VF
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

/-- What `edge0_0` originates from a route of its interface in the block is in its interface. -/
theorem origin_keep (p : BgpProcess) (hid : p.routerId = ⟨2886729734⟩) (hadm : p.ebgpAdminCost = 20)
    (pol : RoutingPolicy)
    (hpol : (configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hx : P 12 x) (hnet : x.network = FatTree.dst) (hb : x.bgp = none) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → P 12 z ∧ z.bgp.isSome = true) (fun _ => True) := by
  simp only [configAt, LeanBatfish.Smt.reduceClosed] at hpol
  simp only [Option.some.injEq] at hpol
  subst hpol
  route_cases x
  case some => simp at hb
  clear hb
  simp only [P, P₀, down, Route.asPath, Route.communities, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, ite_true] at hx hnet ⊢
  subst hnet
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, hid, hadm, P, P₀, down, Route.asPath, Route.communities, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_some]
  all_goals try rfl
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush


/-- `edge0_0` originates a route from its connected route to the destination. -/
theorem origin_deliver (p : BgpProcess) (hid : p.routerId = ⟨2886729734⟩)
    (hadm : p.ebgpAdminCost = 20) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hnet : x.network = FatTree.dst) (hb : x.bgp = none)
    (hproto : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => o.isSome = true) (fun _ => False) := by
  simp only [configAt, LeanBatfish.Smt.reduceClosed] at hpol
  simp only [Option.some.injEq] at hpol
  subst hpol
  route_cases x
  case some => simp at hb
  clear hb
  simp only at hnet hproto
  subst hnet hproto
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, hid, hadm, Option.isSome_some]
  all_goals try rfl
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

end FatTree.Guarded.K4.VF
