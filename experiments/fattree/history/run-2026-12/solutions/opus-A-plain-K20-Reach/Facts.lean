import experiments.fattree.runs.trial.Checks

/-!
# The checks of `Checks.lean`, as propositions
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model


/-- What the checks say of a session over which router `i` (`r`) receives from `k`. -/
structure LinkFacts (i : Nat) (r : Router) (l : BgpLink) (k : Router) : Prop where
  ebgp : l.session.isEbgp = true
  localAs : l.session.localAs = asOfR i
  remoteAs : l.session.remoteAs = asOfR l.sender
  exportPol : ∃ pol, k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy = some pol ∧
    exportShape k.config pol = true
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  sendComm : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  sendExt : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  addPath : l.session.reverse.additionalPaths = false
  inactive : l.session.reverse.advertiseInactive = true
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  importPol : l.session.localEnd.af.importPolicy = none
  kbgp : k.bgp.isSome = true
  krib : k.config.exportBgpFromBgpRib = true
  connected : ∃ b ∈ r.base, b.network = Prefix.make l.session.remoteIp b.network.len ∧ b.nonRouting = false
  unique : ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender
  dist_le : dist i ≤ dist l.sender + 1

/-- What the checks say of router `i` (`r`). -/
structure RouterFacts (i : Nat) (r : Router) (p : BgpProcess) : Prop where
  index : r.index = i
  multipath : (Bgp.ribSettings p).multipath = false
  tie : p.localOriginationTypeTieBreaker = .noPreference
  aggregates : p.aggregates = #[]
  announcements : r.announcements = #[]
  rib : r.config.exportBgpFromBgpRib = true
  statics : r.conditionalStatics = #[]
  generated : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  links : ∀ l ∈ r.bgpLinks, ∃ k, network.routers[l.sender]? = some k ∧ LinkFacts i r l k
  dist_le : dist i ≤ 4
  dist_zero : dist i = 0 ↔ i = e
  closer : dist i ≠ 0 → ∃ l ∈ r.bgpLinks, dist l.sender + 1 = dist i
  base : ∀ b ∈ r.base, b.network = D → i = e
  orig : ∀ name, (name = p.redistributionPolicy ∨ name = p.independentNetworkPolicy) →
    ∀ pol, name.bind r.config.routingPolicies.find? = some pol →
    ∀ x ∈ r.base, x.network = D → ∀ mech, (mech = OriginMechanism.redistribute ∨ mech = .network) →
    ∀ y, Bgp.redistribute r.config p pol mech x = .ok (some y) → fineOrigB y = true

theorem linkFacts_of {i : Nat} {r : Router} {l : BgpLink} (h : linkB i r l = true) :
    ∃ k, network.routers[l.sender]? = some k ∧ LinkFacts i r l k := by
  unfold linkB at h
  split at h
  · cases h
  · rename_i k hk
    refine ⟨k, hk, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
      Array.isEmpty_iff, Option.isNone_iff_eq_none, Array.any_eq_true', Array.all_eq_true',
      bne_iff_ne, ne_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨heb, hla⟩, hra⟩, hpol⟩, hm⟩, hsc⟩, hse⟩, hap⟩, hin⟩, hg⟩, hip⟩, hkb⟩,
      hkr⟩, hcon⟩, huniq⟩, hd⟩ := h
    refine ⟨heb, hla, hra, ?_, hm, hsc, hse, hap, hin, hg, hip, hkb, hkr, ?_, ?_, hd⟩
    · split at hpol
      · exact ⟨_, ‹_›, hpol⟩
      · cases hpol
    · obtain ⟨b, hb, h1, h2⟩ := hcon
      exact ⟨b, hb, h1, h2⟩
    · intro l' hl' heq
      rcases huniq l' hl' with h | h
      · exact absurd heq h
      · exact h

theorem routerFacts (i : Nat) (r : Router) (hr : network.routers[i]? = some r) :
    ∃ p, r.bgp = some p ∧ RouterFacts i r p := by
  have hi : i < 500 := by
    have := (Array.getElem?_eq_some_iff.mp hr).1
    rw [← size_eq]; exact this
  have h := routers_ok ⟨i, hi⟩
  unfold routerB at h
  rw [hr] at h
  dsimp only at h
  cases hp : r.bgp with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    dsimp only at h
    refine ⟨p, rfl, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
      Array.isEmpty_iff, Option.isNone_iff_eq_none, Array.any_eq_true', Array.all_eq_true',
      bne_iff_ne, ne_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hme⟩, hmi⟩, htie⟩, hagg⟩, hann⟩, hrib⟩, hst⟩, hgen⟩, hos⟩, his⟩, hext⟩, hne⟩, hlinks⟩, hd4⟩, hdz⟩, hcl⟩, hbase⟩, horig⟩ := h
    refine ⟨hidx, by simp [Bgp.ribSettings, hme, hmi], htie, hagg, hann, hrib, hst, hgen, hos, his,
      fun l hl => linkFacts_of (hlinks l hl), hd4, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro h0; rw [h0] at hdz; exact Nat.eq_of_beq_eq_true ((beq_self_eq_true 0).symm.trans hdz).symm
      · intro h0; subst h0; exact Nat.eq_of_beq_eq_true (hdz.trans (beq_self_eq_true _))
    · exact fun hne => hcl.resolve_left hne
    · exact fun b hb hD => (hbase b hb).resolve_left (fun h => h hD)
    · intro name hname pol hpol x hx hxD mech hmech y hy
      simp only [List.all_eq_true, List.mem_cons, List.mem_nil_iff, or_false] at horig
      have h1 := horig name hname
      rw [hpol] at h1
      simp only [Array.all_eq_true'] at h1
      have h2 := h1 x hx
      simp only [hxD, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.mem_cons,
        List.mem_nil_iff, or_false] at h2
      have h3 := h2 mech hmech
      rw [hy] at h3
      exact h3

theorem originFacts : ∃ r p pol, network.routers[e]? = some r ∧ r.bgp = some p ∧
    p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
    (∃ x ∈ r.base, x.network = D ∧ x.nonRouting = false) ∧
    ∀ x ∈ r.base, x.network = D → x.nonRouting = false →
      ∃ y, Bgp.redistribute r.config p pol .redistribute x = .ok (some y) := by
  have h := origin_ok
  unfold originB at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i pol hpol
        refine ⟨r, p, pol, hr, hp, hpol, ?_, ?_⟩
        · simp only [Bool.and_eq_true, Array.any_eq_true', beq_iff_eq, Bool.not_eq_true'] at h
          obtain ⟨⟨x, hx, hxD, hxn⟩, _⟩ := h
          exact ⟨x, hx, hxD, hxn⟩
        · intro x hx hxD hxn
          simp only [Bool.and_eq_true, Array.all_eq_true'] at h
          have h2 := h.2 x hx
          simp only [hxD, hxn, bne_self_eq_false, Bool.false_or] at h2
          split at h2
          · exact ⟨_, ‹_›⟩
          · cases h2

end FatTree.Plain.K20.Proof
