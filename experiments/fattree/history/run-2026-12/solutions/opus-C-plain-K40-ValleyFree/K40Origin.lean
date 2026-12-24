import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.runs.trial.Graph

/-!
# Origination at `edge0_0` of the 40-pod fat tree, by the solver on its configuration
-/

set_option maxRecDepth 100000000

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt FatTree.PlainVF Std.WP

/-- The redistribution policy of `edge0_0` makes, of a route for the destination that is not a
BGP route, a route of the origin's interface. -/
theorem origin_fits_vc (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : NameMap.find? (snapshot.configs[1200]!).routingPolicies
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hx : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false) :
    Triple (Bgp.redistribute snapshot.configs[1200]! p pol .redistribute x) True
      (fun o => ∀ z, o = some z → OriginRoute z ∧ z.bgp.isSome = true) (fun _ => True) := by
  simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx hb hg
  subst hb hx hg
  route_vc_prepare [Bgp.redistribute, Option.isSome_none, Bgp.fromMainRib, OriginRoute,
    Option.isSome_some]
  all_goals first | (simp; done) | crush

/-- ... and of its connected route, a route. -/
theorem origin_gen_vc (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : NameMap.find? (snapshot.configs[1200]!).routingPolicies
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hx : x.network = FatTree.dst) (hb : x.bgp = none)
    (hp : x.protocol = .connected) (hg : x.generated = false) :
    Triple (Bgp.redistribute snapshot.configs[1200]! p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx hb hp hg
  subst hb hx hp hg
  route_vc [Bgp.redistribute, Option.isSome_none, Bgp.fromMainRib]

theorem e0_index : ∀ v : Fin network.size, kindAt network v = .e0 → v.val = 1200 := by
  native_decide

theorem e0_bgp : ∀ p, network.routers[1200]!.bgp = some p →
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
      p.independentNetworkPolicy = none := by
  have h : (match network.routers[1200]!.bgp with
    | some p => p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy == none
    | none => true) = true := by native_decide
  intro p hp
  rw [hp] at h
  simpa using h

theorem e0_lt : 1200 < snapshot.configs.size := by native_decide

theorem e0_unique : uniqueHost snapshot (snapshot.configs[1200]'e0_lt).hostname = true := by
  native_decide

theorem e0_hostname :
    network.routers[1200]!.config.hostname = (snapshot.configs[1200]'e0_lt).hostname := by
  native_decide

theorem e0_get : snapshot.configs[1200]'e0_lt = snapshot.configs[1200]! := by
  simp [getElem!_pos, e0_lt]

theorem config_mem_of_eq (s : Snapshot) (N : Network) (hN : N = Network.ofSnapshot s)
    (i : Fin N.size) : N.routers[i].config ∈ s.configs := by
  subst hN; exact config_mem_of_ofSnapshot s i

theorem network_eq : network = Network.ofSnapshot snapshot := by
  unfold network; exact Eq.refl _

/-- The configuration of `edge0_0` in the network is the snapshot's (`config_eq_of_hostname`). -/
theorem e0_config (N : Network) (hN : N = Network.ofSnapshot snapshot)
    (hname : N.routers[1200]!.config.hostname = (snapshot.configs[1200]'e0_lt).hostname)
    (v : Fin N.size) (hv : v.val = 1200) : N.routers[v].config = snapshot.configs[1200]! := by
  have hmem := config_mem_of_eq snapshot N hN v
  have hv' : N.routers[v] = N.routers[1200]! := by
    rw [← hv, getElem!_fin]
  rw [config_eq_of_hostname snapshot hmem e0_lt e0_unique (by rw [hv']; exact hname), e0_get]

theorem e0_policy : (NameMap.find? (snapshot.configs[1200]!).routingPolicies
    "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by native_decide

theorem originVC_of (N : Network) (hN : N = Network.ofSnapshot snapshot)
    (hname : N.routers[1200]!.config.hostname = (snapshot.configs[1200]'e0_lt).hostname)
    (hidx : ∀ v : Fin N.size, kindAt N v = .e0 → v.val = 1200)
    (hbgp : ∀ p, N.routers[1200]!.bgp = some p →
      p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
        p.independentNetworkPolicy = none) : OriginVC N := by
  intro v hk
  have hv := hidx v hk
  have hcfg := e0_config N hN hname v hv
  have hv' : N.routers[v] = N.routers[1200]! := by rw [← hv, getElem!_fin]
  cases hpol : NameMap.find? (snapshot.configs[1200]!).routingPolicies
      "~BGP_REDISTRIBUTION_POLICY:default~" with
  | none => have := e0_policy; rw [hpol] at this; cases this
  | some pol =>
    refine ⟨"~BGP_REDISTRIBUTION_POLICY:default~", pol, fun p hp => hbgp p (hv' ▸ hp),
      by rw [hcfg]; exact hpol, ?_, ?_⟩
    · intro p x hx hb hg
      rw [hcfg]
      exact origin_fits_vc p pol hpol x hx hb hg
    · intro p x hx hb hp hg
      rw [hcfg]
      exact origin_gen_vc p pol hpol x hx hb hp hg

theorem originVC : OriginVC network :=
  originVC_of network network_eq e0_hostname e0_index e0_bgp

end FatTree.Plain.K40
