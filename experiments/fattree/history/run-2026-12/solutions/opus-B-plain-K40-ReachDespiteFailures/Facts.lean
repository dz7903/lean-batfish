import experiments.fattree.runs.trial.Check

/-! # The facts of `netCheck`, as propositions -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The facts about one BGP session of router `i`, received from `l.sender`. -/
structure LinkFacts (N : Network) (i : Nat) (l : BgpLink) (k : Router) : Prop where
  sender : N.routers[l.sender]? = some k
  ne : l.sender ≠ i
  ebgp : l.session.isEbgp = true
  noImport : l.session.localEnd.af.importPolicy = none
  localAs : l.session.localAs = myAs N i
  remoteAs : l.session.remoteAs = myAs N l.sender
  lip : dR N i ≤ dR N l.sender + 1
  trivial : TrivialExport k.config l.session.reverse
  kbgp : k.bgp.isSome = true
  krib : k.config.exportBgpFromBgpRib = true
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  sc : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  se : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]

theorem linkFacts_of {N : Network} {i : Nat} {l : BgpLink} (h : linkB N i l = true) :
    ∃ k, LinkFacts N i l k := by
  unfold linkB at h
  split at h
  · cases h
  · rename_i k hk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true', Array.isEmpty_iff, and_assoc] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
    exact ⟨k, hk, h1, h2, h3, h4, h5, h6, trivialExport_of h7, h8, h9, h10, h11, h12, h13⟩

/-- The facts about router `i`. -/
structure RouterFacts (N : Network) (org : Nat) (i : Nat) (r : Router) : Prop where
  index : r.index = i
  fwd : fwdRouterB r = true
  rib : r.config.exportBgpFromBgpRib = true
  ann : r.announcements = #[]
  ext : r.externalPeers = #[]
  cstat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  aggMain : r.config.generateBgpAggregatesFromMainRib = false
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ p.multipathEbgp = false ∧
    p.multipathIbgp = false ∧ ∀ nm ∈ bgpOrigination r.config p, ∀ pol,
      nm.1.bind r.config.routingPolicies.find? = some pol → ∀ x ∈ r.base, ∀ y,
        Bgp.redistribute r.config p pol nm.2 x = .ok (some y) → redOkB org i y = true
  baseDst : ∀ x ∈ r.base, x.network = dst → x.nonRouting = false → i = org
  links : ∀ l ∈ r.bgpLinks, (∃ k, LinkFacts N i l k) ∧
    (∃ x ∈ r.base, x.nonRouting = false ∧ x.network = Prefix.make l.session.remoteIp x.network.len) ∧
    ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender
  admin : ∀ l ∈ r.bgpLinks, ∀ l' ∈ r.bgpLinks,
    Bgp.adminCost l.session.localEnd.process .bgp = Bgp.adminCost l'.session.localEnd.process .bgp

theorem routerFacts_of {N : Network} {org : Nat} {cdst : Route} {i : Nat} {r : Router}
    (h : routerB N org cdst i r = true) : RouterFacts N org i r := by
  unfold routerB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.isEmpty_iff,
    Option.isNone_iff_eq_none, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hb, hbase, hl⟩ := h
  have hl' := Array.all_eq_true'.mp hl
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, ?_, ?_⟩
  · split at hb
    · cases hb
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff, List.all_eq_true, and_assoc] at hb
      obtain ⟨ha, hm1, hm2, ho⟩ := hb
      refine ⟨p, hp, ha, hm1, hm2, fun nm hnm pol hpol x hx y hy => ?_⟩
      have := ho nm hnm
      simp only [hpol, Array.all_eq_true'] at this
      have := this x hx
      simp only [hy] at this
      exact this
  · intro x hx hn hnr
    have := Array.all_eq_true'.mp hbase x hx
    simpa [hn, hnr] using this
  · intro l hlm
    have := hl' l hlm
    simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true', Bool.not_eq_true',
      beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨hlk, _⟩, ⟨x, hx, hxnr, hxn⟩⟩, hrem⟩ := this
    refine ⟨linkFacts_of hlk, ⟨x, hx, hxnr, hxn⟩, fun l' hl'm heq => ?_⟩
    rcases hrem l' hl'm with h | h
    · exact absurd heq h
    · exact h
  · intro l hlm l' hl'm
    have h1 := hl' l hlm
    have h2 := hl' l' hl'm
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    rw [h1.1.1.2, h2.1.1.2]

/-- The facts about `edge0_0`. -/
structure OriginFacts (N : Network) (org : Nat) (cdst : Route) (r : Router) : Prop where
  router : N.routers[org]? = some r
  as : myAs N org = originAs
  mem : cdst ∈ r.base
  network : cdst.network = dst
  routing : cdst.nonRouting = false
  notBgp : cdst.isBgpRoute = false
  pref : ∀ x ∈ r.base, x.network = dst → x.nonRouting = false →
    Rib.mainPreference x = Rib.mainPreference cdst
  red : ∃ p, r.bgp = some p ∧ ∃ pol, p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
    ∃ y, Bgp.redistribute r.config p pol .redistribute cdst = .ok (some y) ∧ y.network = dst

theorem originFacts_of {N : Network} {org : Nat} {cdst : Route} (h : originB N org cdst = true) :
    ∃ r, OriginFacts N org cdst r := by
  unfold originB at h
  split at h
  · cases h
  · rename_i r hr
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.contains_iff_mem,
      Array.all_eq_true', and_assoc] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    refine ⟨r, hr, h1, h2, h3, h4, h5, fun x hx hn hnr => ?_, ?_⟩
    · have := h6 x hx
      simpa [hn, hnr] using this
    · split at h7
      · cases h7
      · rename_i p hp
        split at h7
        · cases h7
        · rename_i pol hpol
          split at h7
          · rename_i y hy
            exact ⟨p, hp, pol, hpol, y, hy, by simpa using h7⟩
          · cases h7

theorem check_parts {N : Network} {org : Nat} {cdst : Route} (h : netCheck N org cdst = true) :
    N.stepCheck = true ∧ (∃ r, OriginFacts N org cdst r) ∧
      ∀ i (hi : i < N.size), RouterFacts N org i N.routers[i] := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, originFacts_of h2, fun i hi => ?_⟩
  have := h3 i hi
  rw [Array.getElem?_eq_getElem hi] at this
  exact routerFacts_of this

end FatTree.Trial
