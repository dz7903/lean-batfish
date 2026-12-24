import experiments.fattree.runs.trial.Checks

/-!
# One router's update

The invariant (`Inv`) and what one update of a router makes of the routes for the destination:
its candidates (`cands_spec`), and the tables it ends with (`update_spec`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] network

abbrev n : Nat := network.size

/-! ## The facts the checks give -/

theorem routerOk (v : Nat) (hv : v < n) : routerOkB v = true := by
  have h := allRoutersOk
  simp only [allRoutersOkB, List.all_eq_true, List.mem_range] at h
  exact h v hv

/-- What the proof uses of router `v`. -/
structure RouterFacts (v : Nat) (r : Router) : Prop where
  index : r.index = v
  ospf : r.ospf = none
  isis : r.isis = none
  statics : r.conditionalStatics = #[]
  generated : r.vrf.generatedRoutes = #[]
  announcements : r.announcements = #[]
  ribExport : r.config.exportBgpFromBgpRib = true
  aggMain : r.config.generateBgpAggregatesFromMainRib = false
  fwd : fwdRouterB r = true
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false ∧
    p.independentNetworkPolicy = none
  base : ∀ b ∈ r.base, b.network = FatTree.dst → v = o
  links : ∀ l ∈ r.bgpLinks, linkOkB v r l = true
  origin : v = o → originB r = true
  shape : tier r.config.hostname = some 0 →
    shape (asv v) = [] ∨ shape (asv v) = [some 1, some 0] ∨
      shape (asv v) = [some 1, some 2, some 1, some 0]

theorem facts_of {v : Nat} {r : Router} (hr : network.routers[v]? = some r)
    (h : routerOkB v = true) : RouterFacts v r := by
  unfold routerOkB at h
  rw [hr] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hospf⟩, hisis⟩, hst⟩, hgen⟩, hann⟩, hrib⟩, hagg⟩, hfwd⟩, hbgp⟩, hbase⟩,
    hlinks⟩, horig⟩, hshape⟩ := h
  simp only [beq_iff_eq] at hidx
  simp only [Option.isNone_iff_eq_none] at hospf hisis
  simp only [Array.isEmpty_iff] at hst hgen hann
  simp only [Bool.not_eq_true'] at hagg
  simp only [Array.all_eq_true'] at hbase hlinks
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at horig hbase hshape
  refine ⟨hidx, hospf, hisis, hst, hgen, hann, hrib, hagg, hfwd, ?_, ?_, hlinks, ?_, ?_⟩
  · split at hbgp
    · rename_i p hp
      simp only [bgpOkB, Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true',
        Option.isNone_iff_eq_none] at hbgp
      exact ⟨p, hp, hbgp.1.1, hbgp.1.2, hbgp.2⟩
    · cases hbgp
  · intro b hb hd
    rcases hbase b hb with h | h
    · simp [dstB, hd] at h
    · exact beq_iff_eq.mp h
  · intro hv
    rcases horig with h | h
    · exact absurd hv h
    · exact h
  · intro ht
    rcases hshape with h | h
    · exact absurd ht h
    · simp only [beq_iff_eq] at h
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

theorem facts (v : Fin n) : RouterFacts v network.routers[v] :=
  facts_of (Array.getElem?_eq_getElem v.2) (routerOk v v.2)

/-- What the proof uses of a session `l` of router `v`. -/
structure LinkFacts (v : Nat) (r : Router) (l : BgpLink) : Prop where
  lt : l.sender < n
  ne : l.sender ≠ v
  ebgp : l.session.isEbgp = true
  noImport : l.session.localEnd.af.importPolicy = none
  localAs : l.session.localAs = asv v
  remoteAs : l.session.remoteAs = asv l.sender
  step : LocalOk (asv v) (asv l.sender) = true
  plain : PlainSession network.routers[l.sender].config l.session.reverse
  noAdd : l.session.reverse.additionalPaths = false
  noGen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  conn : ∃ b ∈ r.base, b.nonRouting = false ∧ b.network = net31 l.session.remoteIp
  uniq : ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender

theorem linkFacts {v : Nat} {r : Router} {l : BgpLink} (h : linkOkB v r l = true) :
    LinkFacts v r l := by
  unfold linkOkB at h
  split at h
  · cases h
  · rename_i k hk
    have hlt : l.sender < n := (Array.getElem?_eq_some_iff.mp hk).1
    have hkk : network.routers[l.sender] = k := by
      rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none, beq_iff_eq,
      Bool.not_eq_true', Array.isEmpty_iff, Array.any_eq_true', Array.all_eq_true',
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, he⟩, hip⟩, hla⟩, hra⟩, hstep⟩, hpeer⟩, hadd⟩, hgen⟩, hconn⟩, huniq⟩ := h
    refine ⟨hlt, hne, he, hip, hla, hra, hstep, ?_, hadd, hgen, ?_, ?_⟩
    · rw [hkk]
      unfold peerOkB modeAlwaysB at hpeer
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpeer
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpeer
      refine ⟨h1, ?_, h3, h4, ?_⟩
      · split at h2 <;> first | assumption | cases h2
      · split at h5
        · exact ⟨_, ‹_›, h5⟩
        · cases h5
    · exact hconn
    · intro l' hl' heq
      rcases huniq l' hl' with h | h
      · exact absurd heq h
      · exact h

end FatTree.Plain.K20.Sol
