import experiments.fattree.runs.trial.Facts

/-!
# The facts of `Facts.lean`, router by router, as propositions
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

/-- What is known of router `i`. -/
structure RF (i : Nat) (r : Router) : Prop where
  index : r.index = i
  statics : r.conditionalStatics = #[]
  generated : r.vrf.generatedRoutes = #[]
  ospfLocal : r.ospfLocal = #[]
  isisLocal1 : r.isisLocal1 = #[]
  isisLocal2 : r.isisLocal2 = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  announcements : r.announcements = #[]
  externalPeers : r.externalPeers = #[]
  addPath : r.addPathSessions = #[]
  fromRib : r.config.exportBgpFromBgpRib = true
  aggFromMain : r.config.generateBgpAggregatesFromMainRib = false
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[] ∧
    p.independentNetworkPolicy = none
  base : ∀ b ∈ r.base, outside b.network = true ∨
    (i = e00 ∧ b.bgp = none ∧ b.generated = false ∧ b.nonRouting = false ∧ b.admin = 0)
  baseDst : i = e00 → ∃ b ∈ r.base, b.network = FatTree.dst ∧ b.bgp = none ∧
    b.generated = false ∧ b.nonRouting = false ∧ b.admin = 0 ∧ b.metric = 0 ∧ b.protocol = .connected
  links : ∀ l ∈ r.bgpLinks, l.sender < network.size ∧ l.sender ≠ i ∧
    (network.routers[l.sender]!).bgp.isSome = true ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    (∃ b ∈ r.base, coversB b l.session.remoteIp = true) ∧
    ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender

theorem rf_of {i : Nat} {r : Router} (h : routerFacts i r = true) : RF i r := by
  unfold routerFacts at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
    by simpa using h5, by simpa using h6, by simpa using h7, by simpa using h8,
    by simpa using h9, by simpa using h10, by simpa using h11, by simpa using h12,
    by simpa using h13, h14, by simpa using h15, ?_, ?_, ?_, ?_⟩
  · cases hb : r.bgp with
    | none => rw [hb] at h16; simp at h16
    | some p =>
      rw [hb] at h16
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff,
        Option.isNone_iff_eq_none] at h16
      exact ⟨p, rfl, h16.1.1, h16.1.2, h16.2⟩
  · intro b hb
    have := Array.all_eq_true'.mp h17 b hb
    simpa [and_assoc] using this
  · intro he
    have := h18
    simp only [he, beq_self_eq_true, Bool.true_eq, decide_eq_true_eq, forall_const] at this
    simpa [and_assoc] using Array.any_eq_true'.mp this
  · intro l hl
    have := Array.all_eq_true'.mp h19 l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Array.isEmpty_iff, Array.all_eq_true', Bool.or_eq_true, beq_iff_eq] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := this
    refine ⟨a1, a2, a3, a4, a5, a6, Array.any_eq_true'.mp a7, fun l' hl' he => ?_⟩
    rcases a8 l' hl' with h | h
    · exact absurd he h
    · exact h

theorem rf (i : Fin network.size) : RF i.val network.routers[i.val]! := rf_of (facts i)

end FatTree.Plain.K12.Sol
