import experiments.fattree.runs.trial.Defs

/-! The checks as facts. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

structure LinkFacts (C : Ctx) (N : Network) (i : Nat) (r : Router) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  ne : l.sender ≠ i
  ebgp : l.session.isEbgp = true
  las : l.session.localAs = asOf N i
  ras : l.session.remoteAs = asOf N l.sender
  asne : l.session.localAs ≠ l.session.remoteAs
  imp : l.session.localEnd.af.importPolicy = none
  adv : l.session.remoteEnd.af.capabilities.advertiseInactive = true
  mode : l.session.remoteEnd.af.capabilities.allowRemoteAsOut = .always
  pol : ∃ P, N.routers[l.sender]!.config.routingPolicies.find? l.session.remoteEnd.af.exportPolicy = some P ∧
    isAcceptAll N.routers[l.sender]!.config P = true
  kexp : N.routers[l.sender]!.config.exportBgpFromBgpRib = true
  gen : l.session.remoteEnd.peer.generatedRoutes = #[]
  kbgp : N.routers[l.sender]!.bgp.isSome = true
  dist : D C l.session.localAs ≤ D C l.session.remoteAs + 1
  resolv : resolvB r l.session.remoteIp = true

theorem linkFacts {C : Ctx} {N : Network} {i : Nat} {r : Router} {l : BgpLink}
    (h : linkB C N i r l = true) : LinkFacts C N i r l := by
  unfold linkB at h
  split at h
  next hl =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
    have e : N.routers[l.sender]! = N.routers[l.sender] := by simp [hl]
    refine ⟨hl, by simpa using h1, h2, by simpa using h3, by simpa using h4, by simpa using h5,
      by simpa using h6, h7, by simpa using h8, ?_, e ▸ h10, by simpa using h11, e ▸ h12,
      by simpa using h13, h14⟩
    rw [e]
    split at h9
    next P hP => exact ⟨P, hP, h9⟩
    next => cases h9
  next => cases h

structure RouterFacts (C : Ctx) (N : Network) (i : Fin N.size) (p : BgpProcess) : Prop where
  index : N.routers[i].index = i.val
  aggs : p.aggregates = #[]
  exp : N.routers[i].config.exportBgpFromBgpRib = true
  ann : N.routers[i].announcements = #[]
  stat : N.routers[i].conditionalStatics = #[]
  gens : N.routers[i].vrf.generatedRoutes = #[]
  ospf : N.routers[i].ospf = none
  isis : N.routers[i].isis = none
  links : ∀ l ∈ N.routers[i].bgpLinks, LinkFacts C N i N.routers[i] l
  uniq : ∀ l ∈ N.routers[i].bgpLinks, ∀ l' ∈ N.routers[i].bgpLinks,
    l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender
  e0 : i.val = C.e0 → redistB N.routers[i] p = true
  ne0 : i.val ≠ C.e0 → ∀ b ∈ N.routers[i].base, b.network ≠ FatTree.dst

structure AllFacts (C : Ctx) (N : Network) : Prop where
  e0lt : C.e0 < N.size
  a0 : C.a0 = asOf N C.e0
  router : ∀ i : Fin N.size, ∃ p, N.routers[i].bgp = some p ∧ RouterFacts C N i p

theorem allFacts {C : Ctx} {N : Network} (h : allB C N = true) : AllFacts C N := by
  unfold allB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun i => ?_⟩
  have h := h3 i
  simp only [routerB] at h
  cases hp : N.routers[i].bgp with
  | none => rw [hp] at h; cases h
  | some p =>
    refine ⟨p, rfl, ?_⟩
    rw [hp] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    refine ⟨by simpa using h1, by simpa using h2, h3, by simpa using h4, by simpa using h5,
      by simpa using h6, by simpa using h7, by simpa using h8,
      fun l hl => linkFacts (Array.all_eq_true'.mp h9 l hl), ?_, ?_, ?_⟩
    · intro l hl l' hl' he
      have := Array.all_eq_true'.mp (Array.all_eq_true'.mp h10 l hl) l' hl'
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
      rcases this with h | h
      · exact absurd he h
      · exact h
    · intro he; simpa [he] using h11
    · intro he b hb
      simp only [he, ite_false] at h11
      simpa using Array.all_eq_true'.mp h11 b hb
end FatTreeRF
