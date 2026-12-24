import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.DevLinks
import experiments.fattree.runs.trial.Routing

/-!
# Facts for the CB-graph: the origin's redistribution, and checks on the configurations
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

set_option crush.timeout 120

/-! ## The redistribution at `edge0_0`, by the solver -/

/-- What `edge0_0` redistributes of its interface is a BGP route. -/
theorem orig_bgp_vc (p : BgpProcess) (x : Route) (hx : x.network = dst) (h0 : Iface 0 x) :
    Triple (Bgp.redistribute (configAt snapshot 300) p polO .redistribute x) True
      (fun o => ∀ z, o = some z → z.bgp.isSome = true) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [Iface, Route.asPath, Route.communities, Option.map_some, Option.getD_some,
    Option.map_none, Option.getD_none] at h0 hx ⊢
  all_goals subst hx
  all_goals route_vc_prepare [Bgp.redistribute, polO, Bgp.fromMainRib, Route.asPath,
    Route.communities, Option.map_some, Option.getD_some, Option.isSome_some, Option.isSome_none,
    Bool.false_and]
  all_goals first | rfl | crush

/-- `edge0_0` redistributes its connected route for the destination. -/
theorem orig_dev_vc (p : BgpProcess) (x : Route) (hx : x.network = dst) (hb : x.bgp = none)
    (hpr : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 300) p polO .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = dst) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hb hx hpr
  subst hb hx hpr
  route_vc [Bgp.redistribute, polO, Bgp.fromMainRib, Route.asPath, Route.communities,
    Option.map_some, Option.getD_some, Option.isSome_some, Option.isSome_none, Bool.false_and]

/-! ## Checks on the configurations -/

/-- The connected routes that resolve the next hops of a router's BGP neighbors, and, at the
origin, the connected route for the destination; BGP everywhere; sessions that advertise
inactive routes; no session with the router itself. -/
def graphOk (N : Network) (i : Nat) (r : Router) : Bool :=
  r.bgp.isSome &&
  r.bgpLinks.all (fun l => l.sender != i && l.session.reverse.advertiseInactive &&
    r.base.any fun y => y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      Rib.mainPreference y == (0, 0) && !y.nonRouting && !y.nonForwarding) &&
  (kindOf i != 0 || (r.base.any fun y => y.network == dst && Rib.mainPreference y == (0, 0) &&
    !y.nonRouting && y.bgp.isNone && y.protocol == .connected) &&
    r.bgpLinks.all fun l => kindOf l.sender == 3) &&
  (r.bgpLinks.all fun l => decide (l.sender < N.size) && (N.routers[l.sender]?.all fun k => k.bgp.isSome))

def graphsOk (N : Network) : Bool :=
  (List.finRange N.size).all fun i => graphOk N i N.routers[i]

theorem graphs_check : graphsOk network = true := by native_decide

theorem graphOk_of {N : Network} (hN : N = network) (v : Fin N.size) :
    graphOk N v N.routers[v] = true :=
  List.all_eq_true.mp (hN ▸ graphs_check : graphsOk N = true) v (List.mem_finRange v)

theorem step_check : network.stepCheck = true := by native_decide

end FatTree.Open.K20.Sol
