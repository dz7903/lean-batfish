import experiments.fattree.runs.trial.Defs

/-!
# Origination at `edge0_0`: its network statement, by the solver

The redistribution policy is taken from `edge0_0`'s configuration written out as a literal
(the snapshot is a literal term); the BGP process enters only through its router id and eBGP
distance, given as hypotheses (`reduceClosed` must not evaluate the built network, which the
kernel cannot).
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The BGP process of `edge0_0`. -/
def proc12 : BgpProcess := (network.routers[12]!.bgp).get!

theorem proc12_fields : proc12.routerId = ⟨2886729734⟩ ∧ proc12.ebgpAdminCost = 20 := by
  native_decide

/-- Redistribution at `edge0_0` gives only routes of its interface. -/
theorem orig_keeps (p : BgpProcess) (hp1 : p.routerId = ⟨2886729734⟩) (hp2 : p.ebgpAdminCost = 20)
    (pol : RoutingPolicy)
    (hpol : NameMap.find? (configAt snapshot 12).routingPolicies
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → IfaceBgp 0 z) (fun _ => True) := by
  obtain ⟨c, hc⟩ : ∃ c, configAt snapshot 12 = c := ⟨_, rfl⟩
  rw [hc] at hpol ⊢
  simp only [configAt, snapshot, List.getElem!_toArray, List.getElem!_cons_succ,
    List.getElem!_cons_zero] at hc
  subst hc
  simp only [reduceClosed, Option.some.injEq] at hpol
  subst hpol
  have hib : x.isBgpRoute = false := by simp [Route.isBgpRoute, hb]
  simp only [Bgp.redistribute, hib]
  route_vc [Bgp.fromMainRib, IfaceBgp, down, hb, hn, hp1, hp2]

/-- Redistribution at `edge0_0` of its connected route for the destination gives a route of its
interface. -/
theorem orig_delivers (p : BgpProcess) (hp1 : p.routerId = ⟨2886729734⟩)
    (hp2 : p.ebgpAdminCost = 20) (pol : RoutingPolicy)
    (hpol : NameMap.find? (configAt snapshot 12).routingPolicies
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ IfaceBgp 0 z) (fun _ => False) := by
  obtain ⟨c, hc⟩ : ∃ c, configAt snapshot 12 = c := ⟨_, rfl⟩
  rw [hc] at hpol ⊢
  simp only [configAt, snapshot, List.getElem!_toArray, List.getElem!_cons_succ,
    List.getElem!_cons_zero] at hc
  subst hc
  simp only [reduceClosed, Option.some.injEq] at hpol
  subst hpol
  have hib : x.isBgpRoute = false := by simp [Route.isBgpRoute, hb]
  simp only [Bgp.redistribute, hib]
  route_vc [Bgp.fromMainRib, IfaceBgp, down, hb, hn, hp1, hp2, hp]

end FatTree.Open.K4.Trial
