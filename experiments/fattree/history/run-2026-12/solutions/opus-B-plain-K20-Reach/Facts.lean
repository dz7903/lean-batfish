import experiments.fattree.runs.trial.Step

/-!
# What the checks say

`networkB` unfolded into facts about each router and each of its sessions.
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- The facts `linkB` checks. -/
structure LinkFacts (N : Network) (i : Nat) (r : Router) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  ebgp : l.session.isEbgp = true
  localAs : l.session.localAs = asOfR N i
  remoteAs : l.session.remoteAs = asOfR N l.sender
  noImport : l.session.localEnd.af.importPolicy = none
  noAdd : l.session.reverse.additionalPaths = false
  inact : l.session.reverse.advertiseInactive = true
  noGen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  sc : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  sx : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  dist : distR N i ≤ distR N l.sender + 1
  conn : ∃ c ∈ r.base, topB c = true ∧ coversB c l.session.remoteIp = true
  uniq : ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender
  sender : ∃ k, N.routers[l.sender]? = some k ∧ k.config.exportBgpFromBgpRib = true ∧
    (∃ p, k.bgp = some p) ∧ ∃ pol,
      k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy = some pol ∧
      acceptAllShape k.config pol = true

theorem linkFacts_of {N : Network} {i : Nat} {r : Router} {l : BgpLink}
    (h : linkB N i r l = true) : LinkFacts N i r l := by
  unfold linkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true', Array.isEmpty_iff, Array.any_eq_true', Array.all_eq_true',
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, he⟩, hla⟩, hra⟩, hip⟩, hadd⟩, hin⟩, hgen⟩, hmode⟩, hsc⟩, hsx⟩,
    hd⟩, hconn⟩, huniq⟩, hk⟩ := h
  refine ⟨hlt, he, hla, hra, hip, hadd, hin, hgen, hmode, hsc, hsx, hd, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, h1, h2⟩ := hconn
    exact ⟨c, hc, h1, h2⟩
  · intro l' hl' heq
    rcases huniq l' hl' with h | h
    · exact absurd heq h
    · exact h
  · split at hk
    · rename_i k hk'
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hk
      obtain ⟨⟨hrib, hp⟩, hpol⟩ := hk
      split at hpol
      · rename_i pol hpol'
        exact ⟨k, hk', hrib, hp, pol, hpol', hpol⟩
      · cases hpol
    · cases hk

/-- The facts `routerB` checks. -/
structure RouterFacts (N : Network) (i : Nat) (r : Router) : Prop where
  index : r.index = i
  ann : r.announcements = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  stat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  rib : r.config.exportBgpFromBgpRib = true
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧
    (Bgp.ribSettings p).localOriginationTieBreaker = .noPreference ∧
    ∀ x ∈ r.base, x.network = FatTree.dst → x.isBgpRoute = false →
      topB x = true ∧ redistOkB r.config p x = true ∧ distR N i = 0
  links : ∀ l ∈ r.bgpLinks, LinkFacts N i r l

theorem routerFacts_of {N : Network} {i : Nat} {r : Router} (hr : N.routers[i]? = some r)
    (h : routerB N i = true) : RouterFacts N i r := by
  unfold routerB at h
  rw [hr] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Array.isEmpty_iff,
    Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidx, hann⟩, hospf⟩, hisis⟩, hstat⟩, hgen⟩, hrib⟩, hbgp⟩, hlinks⟩ := h
  refine ⟨hidx, hann, hospf, hisis, hstat, hgen, hrib, ?_, fun l hl => linkFacts_of (hlinks l hl)⟩
  split at hbgp
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq, Array.all_eq_true',
      Bool.or_eq_true, bne_iff_ne, ne_eq] at hbgp
    obtain ⟨⟨hagg, htb⟩, hbase⟩ := hbgp
    refine ⟨p, hp, hagg, htb, fun x hx hnet hnb => ?_⟩
    rcases hbase x hx with (h | h) | h
    · exact absurd hnet h
    · rw [hnb] at h; cases h
    · exact ⟨h.1.1, h.1.2, h.2⟩
  · cases hbgp

theorem routerFacts {N : Network} (hN : networkB N = true) (v : Fin N.size) :
    RouterFacts N v N.routers[v] := by
  unfold networkB at hN
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hN
  exact routerFacts_of (by simp) (hN.2 v v.isLt)

theorem stepCheck_of {N : Network} (hN : networkB N = true) : N.stepCheck = true := by
  unfold networkB at hN
  simp only [Bool.and_eq_true] at hN
  exact hN.1

end FatTree.Plain.K20.Proof
