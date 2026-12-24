import experiments.fattree.runs.trial.Checks

/-! # The structural facts, one router at a time -/

namespace FatTree.Open.K12.Trial

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

theorem getElem_fin (i : Fin network.size) : network.routers[i.val]! = network.routers[i] :=
  getElem!_pos network.routers i.val i.isLt

theorem stepCheck_ok : network.stepCheck = true := by
  have h := allCheck_ok
  simp only [allCheck, Bool.and_eq_true] at h
  exact h.1.1

theorem e00Check_ok : e00Check = true := by
  have h := allCheck_ok
  simp only [allCheck, Bool.and_eq_true] at h
  exact h.2

theorem routerCheck_ok (i : Fin network.size) : routerCheck i = true := by
  have h := allCheck_ok
  simp only [allCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1.2 i i.isLt

/-- What the checks say of router `i`. -/
structure Facts (i : Fin network.size) : Prop where
  index : network.routers[i].index = i
  fwd : fwdRouterB network.routers[i] = true
  ospf : network.routers[i].ospf = none
  isis : network.routers[i].isis = none
  statics : network.routers[i].conditionalStatics = #[]
  gens : network.routers[i].vrf.generatedRoutes = #[]
  ospfLocal : network.routers[i].ospfLocal.all (outsideB block ·.network) = true
  isisLocal1 : network.routers[i].isisLocal1.all (outsideB block ·.network) = true
  isisLocal2 : network.routers[i].isisLocal2.all (outsideB block ·.network) = true
  announcements : network.routers[i].announcements.all (outsideB block ·.network) = true
  base : ∀ y ∈ network.routers[i].base, block y.network = true →
    roleOf i = .e00 ∧ y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected
  bgp : ∃ p, network.routers[i].bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true ∧
    (Bgp.ribSettings p).multipath = false
  ext : ∀ e ∈ network.routers[i].externalPeers, rejectsNet dst network.routers[i].config e.2 = true
  links : ∀ l ∈ network.routers[i].bgpLinks, l.sender < network.size ∧ l.sender ≠ i ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    ∃ y ∈ network.routers[i].base, y.network = linkPrefix l.session.remoteIp ∧ y.nonRouting = false

theorem facts (i : Fin network.size) : Facts i := by
  have h := routerCheck_ok i
  simp only [routerCheck, getElem_fin, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hfwd⟩, hospf⟩, hisis⟩, hst⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hann⟩, hbase⟩,
    hbgp⟩, hext⟩, hlinks⟩ := h
  refine ⟨hidx, hfwd, hospf, hisis, hst, hgen, ?_, ?_, ?_, ?_, ?_, ?_, hext, ?_⟩
  · exact Array.all_eq_true'.mpr hol
  · exact Array.all_eq_true'.mpr hi1
  · exact Array.all_eq_true'.mpr hi2
  · exact Array.all_eq_true'.mpr hann
  · intro y hy hb
    rcases hbase y hy with h | h
    · rw [hb] at h; cases h
    · simpa [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, and_assoc] using h
  · revert hbgp
    cases network.routers[i].bgp with
    | none => simp
    | some p =>
      intro hp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      exact ⟨p, rfl, hp.1, hp.2⟩
  · intro l hl
    have := hlinks l hl
    simp only [linkCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      Bool.not_eq_true', Array.any_eq_true', beq_iff_eq] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨y, hy, h5, h6⟩⟩ := this
    exact ⟨h1, h2, h3, h4, y, hy, h5, h6⟩

/-- What the checks say of `edge0_0`. -/
structure E00Facts : Prop where
  lt : 108 < network.size
  ltc : 108 < snapshot.configs.size
  only : ∀ i : Fin network.size, roleOf i = .e00 → i.val = 108
  role : roleOf 108 = .e00
  base : ∃ y ∈ network.routers[108]!.base, y.network = dst ∧ y.nonRouting = false
  host : network.routers[108]!.config.hostname = snapshot.configs[108]!.hostname
  unique : uniqueHost snapshot snapshot.configs[108]!.hostname = true
  bgp : network.routers[108]!.bgp = some p0
  fromRib : c0.exportBgpFromBgpRib = true
  policy : ((p0.redistributionPolicy).bind c0.routingPolicies.find?).isSome = true

theorem e00Facts : E00Facts := by
  have h := e00Check_ok
  simp only [e00Check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Array.any_eq_true', Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hltc⟩, honly⟩, hrole⟩, ⟨y, hy, hyn, hyr⟩⟩, hhost⟩, huniq⟩, hbgp⟩, hrib⟩,
    hpol⟩ := h
  refine ⟨hlt, hltc, fun i hi => ?_, hrole, ⟨y, hy, hyn, hyr⟩, hhost, huniq, hbgp, hrib, hpol⟩
  rcases honly i i.isLt with h | h
  · exact absurd hi h
  · exact h

end FatTree.Open.K12.Trial
