import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.VcK40

/-!
# R. Every router reaches the destination (40 pods, policy `plain`)

The CB-graph of `Graph.lean` (`FatTree.Plain.Trial.graph`), instantiated with the fat tree with
40 pods: the verification conditions of its links, of the selection and of `edge0_0`'s
redistribution are the solver's (`VcK40.lean`); the checks on the topology, the configuration
literals and the CB-graph's connectivity are computed.
-/

namespace FatTree.Plain.K40

set_option maxRecDepth 1000000

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt FatTree.Plain.Trial Std.WP

/-- `edge0_0` is router 1200, the only router of class 0. -/
theorem cls_zero : ∀ i : Fin network.size, clsAt network i = 0 → i.val = 1200 := by
  have h : (List.finRange network.size).all
      (fun i => clsAt network i != 0 || i.val == 1200) = true := by native_decide
  intro i hi
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, bne_iff_ne,
    ne_eq, beq_iff_eq] at h
  exact (h i).resolve_left (by simpa using hi)

theorem snapshot_size : 1200 < snapshot.configs.size := by native_decide

/-- A configuration of a snapshot's network is one of the snapshot's. -/
theorem cfgOf_mem (s : Snapshot) (N : Network) (hN : N = Network.ofSnapshot s) (u : Nat)
    (hu : u < N.size) : cfgOf N u ∈ s.configs := by
  subst hN
  rw [cfgOf_eq (N := Network.ofSnapshot s) ⟨u, hu⟩]
  exact config_mem_of_ofSnapshot s ⟨u, hu⟩

theorem network_eq : network = Network.ofSnapshot snapshot := by unfold network; rfl

/-- `edge0_0`'s configuration is the snapshot's literal one. -/
theorem config00 : cfgOf network 1200 = cfg00 := by
  have hc := cfgOf_mem snapshot network network_eq 1200 (by native_decide)
  have hu : uniqueHost snapshot (snapshot.configs[1200]'snapshot_size).hostname = true := by
    native_decide
  have hn : (cfgOf network 1200).hostname = (snapshot.configs[1200]'snapshot_size).hostname := by
    native_decide
  rw [config_eq_of_hostname snapshot hc snapshot_size hu hn]
  exact (getElem!_pos snapshot.configs 1200 snapshot_size).symm

theorem fromRib00 : cfg00.exportBgpFromBgpRib = true := by
  rw [← config00]; native_decide

theorem bgpAt (N : Network) (i : Fin N.size) {u : Nat} (hi : i.val = u) {p : BgpProcess}
    (hp : N.routers[i].bgp = some p) : (N.routers[u]?).bind (·.bgp) = some p := by
  subst hi
  rw [Array.getElem?_eq_getElem i.isLt]
  exact hp

theorem configAt (N : Network) (i : Fin N.size) {u : Nat} (hi : i.val = u) :
    N.routers[i].config = cfgOf N u := by
  subst hi
  exact (cfgOf_eq i).symm

/-- `edge0_0` redistributes with one policy. -/
theorem bgp00 : ((network.routers[1200]?).bind (·.bgp)).map (fun p =>
    (p.redistributionPolicy, p.independentNetworkPolicy)) =
      some (some "~BGP_REDISTRIBUTION_POLICY:default~", none) := by native_decide

theorem policies_of {N : Network} {u : Nat} {p : BgpProcess}
    (hb : (N.routers[u]?).bind (·.bgp) = some p)
    (h : ((N.routers[u]?).bind (·.bgp)).map (fun p =>
      (p.redistributionPolicy, p.independentNetworkPolicy)) = some (some "~BGP_REDISTRIBUTION_POLICY:default~", none)) :
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
      p.independentNetworkPolicy = none := by
  rw [hb] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  exact h

/-- The origination of a router that redistributes with the one policy. -/
theorem origination_of {c c0 : Configuration} {p : BgpProcess} (hc : c = c0)
    (hrib : c0.exportBgpFromBgpRib = true)
    (hr : p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~")
    (hind : p.independentNetworkPolicy = none) {name : Option String} {mech : OriginMechanism}
    (hn : (name, mech) ∈ bgpOrigination c p) {pol : RoutingPolicy}
    (hpol : name.bind c.routingPolicies.find? = some pol) :
    mech = .redistribute ∧
      c0.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol := by
  subst hc
  simp only [bgpOrigination, hrib, ↓reduceIte, hr, hind, List.mem_cons, Prod.mk.injEq,
    List.mem_nil_iff, or_false] at hn
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, by simpa using hpol⟩
  · simp at hpol

theorem hyps : Hyps network where
  step := by native_decide
  checks := by native_decide
  inv := inv40_ok
  del := del40_ok
  dom c h0 h5 := by
    match c, h0, h5 with
    | 1, _, _ => exact dom1
    | 2, _, _ => exact dom2
    | 3, _, _ => exact dom3
    | 4, _, _ => exact dom4
    | 5, _, _ => exact dom5
  redist i hi p hp name mech hn pol hpol x hx hxn := by
    have hi' := cls_zero i hi
    have hc := (configAt network i hi').trans config00
    obtain ⟨hr, hind⟩ := policies_of (bgpAt network i hi' hp) bgp00
    obtain ⟨rfl, hpol'⟩ := origination_of hc fromRib00 hr hind hn hpol
    rw [hc]
    exact triple_weaken (redist_vc p pol hpol' x hx hxn) fun _ h => h
  redistSome i hi p hp := by
    have hi' := cls_zero i hi
    have hc := (configAt network i hi').trans config00
    obtain ⟨hr, _⟩ := policies_of (bgpAt network i hi' hp) bgp00
    have hpol : ∃ pol, cfg00.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
        some pol := by
      simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq, exists_eq']
    obtain ⟨pol, hpol⟩ := hpol
    refine ⟨p.redistributionPolicy, .redistribute, ?_, pol, ?_, ?_⟩
    · rw [hc]; simp [bgpOrigination, fromRib00]
    · rw [hc, hr]; exact hpol
    · rw [hc]; exact redist_vc p pol hpol

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  reach_of hyps (by native_decide)

end FatTree.Plain.K40
