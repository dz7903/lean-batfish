import experiments.fattree.runs.trial.Facts

/-!
# What the structural facts give, router by router
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

attribute [local irreducible] snapshot

theorem network_eq : network = Network.ofSnapshot snapshot := rfl

set_option maxRecDepth 20000 in
theorem cfg_mem_gen (N : Network) (hN : N = Network.ofSnapshot snapshot) (i : Fin N.size) :
    (N.routers[i.val]'i.isLt).config ∈ snapshot.configs := by
  subst hN; exact config_mem_of_ofSnapshot (s := snapshot) (m := fun _ => true) i

attribute [local irreducible] network

/-- The router at index `i`. -/
abbrev R (i : Fin network.size) : Router := network.routers[i]

theorem facts (i : Fin network.size) : routerFacts i.val = true := routerFacts_all i

theorem getElem!_eq (i : Fin network.size) : network.routers[i.val]! = R i := by
  simp [R, getElem!_pos network.routers i.val i.isLt]

theorem facts' (i : Fin network.size) :
    let r := R i
    r.index == i.val && network.routerOkB r &&
    r.conditionalStatics.all (outsideB blk ·.network) &&
    r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
    r.ospfLocal.all (outsideB blk ·.network) && r.isisLocal1.all (outsideB blk ·.network) &&
    r.isisLocal2.all (outsideB blk ·.network) && r.ospf.isNone && r.isis.isNone &&
    r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
    r.announcements.all (outsideB blk ·.network) && r.externalPeers.isEmpty &&
    r.config.exportBgpFromBgpRib &&
    (match r.bgp with
      | some p => p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath
      | none => false) &&
    r.bgpLinks.all (linkFacts i r) && r.base.all (baseOk i) &&
    ((roleOf i == .e00) == (i.val == e00)) &&
    decide (i.val < snapshot.configs.size) &&
    uniqueHost snapshot r.config.hostname &&
    r.config.hostname == (snapshot.configs[i.val]!).hostname = true := by
  have := facts i
  simp only [routerFacts, getElem!_eq] at this
  exact this

theorem cfg_mem (i : Fin network.size) : (R i).config ∈ snapshot.configs := cfg_mem_gen network network_eq i

/-- What the structural facts say about router `i`. -/
structure RF (i : Fin network.size) : Prop where
  index : (R i).index = i.val
  ok : network.routerOkB (R i) = true
  statics : (R i).conditionalStatics.all (outsideB blk ·.network) = true
  gens : (R i).vrf.generatedRoutes.all (outsideB blk ·.network) = true
  ospfLocal : (R i).ospfLocal.all (outsideB blk ·.network) = true
  isis1 : (R i).isisLocal1.all (outsideB blk ·.network) = true
  isis2 : (R i).isisLocal2.all (outsideB blk ·.network) = true
  ospf : (R i).ospf = none
  isis : (R i).isis = none
  ospfLinks : (R i).ospfLinks = #[]
  isisLinks : (R i).isisLinks = #[]
  anns : (R i).announcements.all (outsideB blk ·.network) = true
  ext : (R i).externalPeers = #[]
  exp : (R i).config.exportBgpFromBgpRib = true
  bgp : ∃ p, (R i).bgp = some p ∧ p.aggregates.all (outsideB blk ·.network) = true ∧
    (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ (R i).bgpLinks, linkFacts i (R i) l = true
  base : ∀ b ∈ (R i).base, baseOk i b = true
  role : roleOf i = .e00 ↔ i.val = e00
  cfg : (R i).config = configAt snapshot i

theorem rf (i : Fin network.size) : RF i := by
  have h := facts' i
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hok⟩, hst⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospf⟩, hisis⟩, hol'⟩,
    hil⟩, hann⟩, hext⟩, hexp⟩, hbgp⟩, hlinks⟩, hbase⟩, hrole⟩, hsz⟩, huniq⟩, hhost⟩ := h
  refine ⟨hidx, hok, Array.all_eq_true'.mpr hst, Array.all_eq_true'.mpr hgen,
    Array.all_eq_true'.mpr hol, Array.all_eq_true'.mpr hi1, Array.all_eq_true'.mpr hi2, hospf,
    hisis, hol', hil, Array.all_eq_true'.mpr hann, hext, hexp, ?_, hlinks, hbase, ?_, ?_⟩
  · revert hbgp
    cases (R i).bgp with
    | none => simp
    | some p => simp only [Bool.and_eq_true, Bool.not_eq_true']; exact fun h => ⟨p, rfl, h⟩
  · constructor
    · intro h
      rw [h, show (Role.e00 == Role.e00) = true from rfl] at hrole
      exact beq_iff_eq.mp hrole.symm
    · intro h
      rw [show (i.val == e00) = true from beq_iff_eq.mpr h] at hrole
      exact beq_iff_eq.mp hrole
  · rw [hhost, getElem!_pos snapshot.configs i.val hsz] at huniq
    have := config_eq_of_hostname snapshot (cfg_mem i) hsz huniq ?_
    · rw [this, configAt_eq, getElem!_pos snapshot.configs i.val hsz]
    · rw [hhost, getElem!_pos snapshot.configs i.val hsz]

end FatTree.Guarded.K20.Sol
