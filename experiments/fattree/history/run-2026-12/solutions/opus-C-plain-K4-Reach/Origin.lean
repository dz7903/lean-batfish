import experiments.fattree.runs.trial.Inv

/-!
# What `edge0_0` originates

Its redistribution of its connected route into BGP, on its literal configuration, by `route_vc`.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- `edge0_0`'s BGP process, in its configuration. -/
def proc12 : Option BgpProcess := ((configAt snapshot 12).vrfs[0]!).2.bgpProcess

theorem proc12_eq : network.routers[12]!.bgp = proc12 := by native_decide

/-- The name of `edge0_0`'s redistribution policy. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

theorem proc12_redist {p : BgpProcess} (hp : network.routers[12]!.bgp = some p) :
    p.redistributionPolicy = some redistName := by
  rw [proc12_eq] at hp
  simp only [proc12, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hp
  subst hp; rfl

set_option maxHeartbeats 0 in
/-- **Redistribution of the connected route gives `edge0_0`'s own BGP route.** -/
theorem origin_strong {p : BgpProcess} (hp : network.routers[12]!.bgp = some p) {pol : RoutingPolicy}
    (hpol : (configAt snapshot 12).routingPolicies.find? redistName = some pol) (x : Route)
    (hn : x.network = FatTree.dst) (hb : x.bgp = none) (hpr : x.protocol = .connected)
    (hg : x.generated = false) :
    Triple (Bgp.redistribute (configAt snapshot 12) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ OwnBgp z) (fun _ => False) := by
  rw [proc12_eq] at hp
  simp only [proc12, redistName, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hp hpol
  subst hp hpol
  obtain ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩ := x
  simp only at hn hb hpr hg
  subst hn hb hpr hg
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, OwnBgp, Route.isBgpRoute]
  all_goals try simp only [Option.isSome_none, Bool.false_eq_true] at *
  all_goals crush

theorem origin_vc : OriginVc := by
  intro p hp name mech hnm pol hpol x hn hb hpr hg
  have hexp : (configAt snapshot 12).exportBgpFromBgpRib = true := by
    rw [← cfg_eq ⟨12, fin12⟩]
    have := of_allRouters chk_empty ⟨12, fin12⟩
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hnm
  rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [proc12_redist hp] at hpol
    exact triple_weaken (origin_strong hp hpol x hn hb hpr hg) fun z hz => hz
  · rw [proc12_eq] at hp
    simp only [proc12, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hp
    subst hp
    simp at hpol

end FatTree.Plain.K4.Sol
