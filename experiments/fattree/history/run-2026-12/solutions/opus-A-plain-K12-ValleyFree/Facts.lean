import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Exports

/-! What the checks say, for any network that passes them. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model

variable {N : Network} {d : Array Nat} {u : Array (List Nat)}

theorem allB_parts (h : allB N d u = true) : N.routers.size = 180 ∧ d[origin]! = 0 ∧
    u[origin]! = [] ∧
    (∀ i, i < 180 → plainRouterB i N.routers[i]! = true ∧ fwdRouterB N.routers[i]! = true ∧
      (∀ l ∈ links N i, linkB N d u i l = true) ∧
      (∀ l ∈ links N i, ∀ l' ∈ links N i, l.session.remoteIp = l'.session.remoteIp →
        l.sender = l'.sender) ∧
      d[i]! ≤ 4 ∧ (i ≠ origin → ∃ l ∈ links N i, d[i]! = d[l.sender]! + 1)) ∧
    (∀ i j, i < 180 → j < 180 → asnT N i = asnT N j → i = j) ∧ originB N = true ∧
    (∀ i : Fin N.size, tier (hostOf N i) = some 0 →
      [[0], [0, 1, 0], [0, 1, 2, 1, 0]].contains (u[i.val]! ++ [0]) = true) := by
  simp only [allB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Array.all_eq_true', Array.any_eq_true', bne_iff_ne, ne_eq,
    Bool.or_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hd⟩, hU⟩, hall⟩, hinj⟩, ho⟩, hedge⟩ := h
  refine ⟨hs, hd, hU, ?_, ?_, ho, ?_⟩
  · intro i hi
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hall i hi
    refine ⟨h1, h2, h3, ?_, h5, ?_⟩
    · intro l hl l' hl' heq
      rcases h4 l hl l' hl' with h | h
      · exact absurd heq h
      · exact h
    · intro hne
      rcases h6 with h | h
      · exact absurd h hne
      · exact h
  · intro i j hi hj he
    rcases hinj i hi j hj with h | h
    · exact absurd he h
    · exact h
  · intro i hi
    rcases hedge i with h | h
    · exact absurd hi h
    · exact h

theorem links_eq (i : Fin N.size) : links N i.val = N.routers[i].bgpLinks := by
  unfold links
  rw [Array.getElem?_eq_getElem i.isLt]
  rfl

theorem getElem!_eq (i : Fin N.size) : N.routers[i.val]! = N.routers[i] :=
  getElem!_pos N.routers i.val i.isLt

structure LinkOk (N : Network) (d : Array Nat) (u : Array (List Nat)) (i : Nat) (l : BgpLink) :
    Prop where
  lt : l.sender < 180
  ebgp : l.session.isEbgp = true
  impPol : l.session.localEnd.af.importPolicy = none
  addp : l.session.reverse.additionalPaths = false
  adv : l.session.reverse.advertiseInactive = true
  gen : l.session.remoteEnd.peer.generatedRoutes = #[]
  sc : l.session.remoteEnd.af.capabilities.sendCommunity = false
  se : l.session.remoteEnd.af.capabilities.sendExtendedCommunity = false
  mode : l.session.remoteEnd.af.capabilities.allowRemoteAsOut = .always
  pol : ∃ k, N.routers[l.sender]? = some k ∧ ∃ pol,
    k.config.routingPolicies.find? l.session.remoteEnd.af.exportPolicy = some pol ∧
    isAcceptAll k.config pol = true
  tri : d[i]! ≤ d[l.sender]! + 1
  las : l.session.localAs = asnT N i
  ras : l.session.remoteAs = asnT N l.sender
  conn : ∃ c ∈ (N.routers[i]?.map (·.base)).getD #[],
    c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧ c.nonRouting = false
  toOrigin : l.sender = origin → l.session.remoteAs = originAs
  atOrigin : i = origin → l.session.localAs = originAs
  tight : d[i]! = d[l.sender]! + 1 →
    (tierOfAs N l.session.remoteAs).map (u[l.sender]! ++ [·]) = some u[i]!

theorem linkOk_of {i : Nat} {l : BgpLink} (h : linkB N d u i l = true) : LinkOk N d u i l := by
  simp only [linkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none, Array.isEmpty_iff, Array.any_eq_true', bne_iff_ne, ne_eq,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h17⟩, h18⟩ := h
  refine ⟨by simpa using h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h12, h13, h14, ?_, ?_, ?_, ?_⟩
  · split at h10
    · rename_i k hk
      split at h10
      · rename_i pol hpol
        exact ⟨k, hk, pol, hpol, h10⟩
      · cases h10
    · cases h10
  · obtain ⟨c, hc, h⟩ := h15
    exact ⟨c, hc, h⟩
  · intro he; rcases h16 with h | h
    · exact absurd he h
    · exact h
  · intro he; rcases h17 with h | h
    · exact absurd he h
    · exact h
  · intro he; rcases h18 with h | h
    · exact absurd he h
    · exact h

theorem LinkOk.plainExport {i : Nat} {l : BgpLink} (h : LinkOk N d u i l) {k : Router}
    (hk : N.routers[l.sender]? = some k) : PlainExport k.config l.session.reverse := by
  obtain ⟨k', hk', pol, hpol, hacc⟩ := h.pol
  rw [hk] at hk'; cases hk'
  exact ⟨⟨pol, hpol, hacc⟩, h.ebgp, h.sc, h.se, h.mode⟩

structure RouterOk (i : Nat) (r : Router) : Prop where
  index : r.index = i
  ospf : r.ospf = none
  isis : r.isis = none
  statics : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  ann : r.announcements = #[]
  ext : r.externalPeers = #[]
  rib : r.config.exportBgpFromBgpRib = true
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  base : i ≠ origin → ∀ c ∈ r.base, c.network ≠ dst

theorem routerOk_of {i : Nat} {r : Router} (h : plainRouterB i r = true) : RouterOk i r := by
  simp only [plainRouterB, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Bool.or_eq_true, Array.all_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · split at h9
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h9
      exact ⟨p, hp, h9⟩
    · cases h9
  · intro hi c hc
    rcases h10 with h | h
    · exact absurd h hi
    · exact h c hc

end FatTree.Plain.K12.Trial
