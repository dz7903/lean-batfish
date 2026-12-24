import experiments.fattree.runs.trial.Check

/-!
# The checked facts, as propositions
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxRecDepth 100000

attribute [local irreducible] network

theorem config_mem (i : Fin network.size) : (network.routers[i]).config ∈ snapshot.configs := by
  have h : ∀ (N : Network), N = Network.ofSnapshot snapshot → ∀ j : Fin N.size, (N.routers[j]).config ∈ snapshot.configs := by
    intro N hN j; subst hN; exact config_mem_of_ofSnapshot snapshot j
  exact h network (by unfold network; rfl) i

/-- What `routerOk` says of router `i`. -/
structure Facts (i : Fin network.size) : Prop where
  index : (network.routers[i]).index = i.1
  base : ∀ y ∈ (network.routers[i]).base, outsideB block y.network = true ∨
    (role i.1 = .E00 ∧ y.bgp = none ∧ y.generated = false)
  statics : (network.routers[i]).conditionalStatics.all (outsideB block ·.network) = true
  generated : (network.routers[i]).vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : (network.routers[i]).ospfLocal.all (outsideB block ·.network) = true
  isisLocal1 : (network.routers[i]).isisLocal1.all (outsideB block ·.network) = true
  isisLocal2 : (network.routers[i]).isisLocal2.all (outsideB block ·.network) = true
  ospf : (network.routers[i]).ospf = none
  isis : (network.routers[i]).isis = none
  ospfLinks : (network.routers[i]).ospfLinks = #[]
  isisLinks : (network.routers[i]).isisLinks = #[]
  announcements : (network.routers[i]).announcements = #[]
  externalPeers : (network.routers[i]).externalPeers = #[]
  bgp : ∃ p, (network.routers[i]).bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true
  links : ∀ l ∈ (network.routers[i]).bgpLinks, l.session.reverse.additionalPaths = false ∧
    l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    l.sender < network.size ∧ l.sender ≠ i.1 ∧
    ∃ c ∈ (network.routers[i]).base, c.network = Prefix.make l.session.remoteIp c.network.len ∧
      c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false ∧ c.nonForwarding = false
  config : (network.routers[i]).config = configAt snapshot i.1

theorem facts (i : Fin network.size) : Facts i := by
  have h := routerOk_all i
  unfold routerOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Bool.or_eq_true,
    Option.isNone_iff_eq_none, Array.isEmpty_iff, decide_eq_true_eq, Bool.not_eq_true',
    bne_iff_ne, ne_eq, Array.any_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h17⟩, h18⟩ := h
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, h8, h9, h10, h11, h12, h13, ?_, ?_, ?_⟩
  · intro y hy
    rcases h2 y hy with h | ⟨⟨h, h'⟩, h''⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h', by simpa using h''⟩
  · exact Array.all_eq_true'.mpr h3
  · exact Array.all_eq_true'.mpr h4
  · exact Array.all_eq_true'.mpr h5
  · exact Array.all_eq_true'.mpr h6
  · exact Array.all_eq_true'.mpr h7
  · revert h14
    split
    · rename_i p hp
      intro h
      exact ⟨p, hp, ((Bool.and_eq_true _ _).mp h).1⟩
    · intro h; cases h
  · intro l hl
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, c, hcm, hcc⟩ := h15 l hl
    obtain ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩ := hcc
    exact ⟨ha, hb, Array.all_eq_true'.mpr hc, hd, he, c, hcm, hc1, hc2, hc3, hc4, hc5⟩
  · have hmem := config_mem i
    have := config_eq_of_hostname snapshot hmem h16 (by simpa [getElem!_pos, h16] using h17)
      (by simpa [getElem!_pos, h16] using h18)
    rw [configAt_eq, getElem!_pos snapshot.configs i.1 h16]
    exact this

end FatTree.Irregular.K12.Proof

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxRecDepth 100000

attribute [local irreducible] network

/-- What `e00Ok` says of `edge0_0`. -/
structure E00Facts : Prop where
  isE00 : role e00.1 = .E00
  unique : ∀ i : Fin network.size, role i.1 = .E00 → i = e00
  exp : (network.routers[e00]).config.exportBgpFromBgpRib = true
  pol : ∃ pol, (configAt snapshot e00.1).routingPolicies.find? redistName = some pol
  bgp : ∃ p, (network.routers[e00]).bgp = some p ∧ p.redistributionPolicy = some redistName ∧
    p.independentNetworkPolicy = none
  base : ∃ c ∈ (network.routers[e00]).base, c.network = FatTree.dst ∧ c.protocol = .connected ∧
    c.bgp = none ∧ c.generated = false ∧ c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false

theorem e00Facts : E00Facts := by
  have h := e00Ok_eq
  unfold e00Ok at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true', Option.isSome_iff_exists,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hr, hall⟩, hexp⟩, hpol⟩, hbgp⟩, hbase⟩ := h
  refine ⟨hr, fun i hi => (hall i).resolve_left (fun h => h hi), hexp, ?_, ?_, ?_⟩
  · rw [← (facts e00).config]; exact hpol
  · revert hbgp
    split
    · rename_i p hp
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      exact ⟨p, hp, h.1, h.2⟩
    · intro h; cases h
  · obtain ⟨c, hc, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩ := hbase
    exact ⟨c, hc, h1, h2, h3, h4, h5, h6, h7⟩

end FatTree.Irregular.K12.Proof
