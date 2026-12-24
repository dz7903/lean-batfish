import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-!
# Walks in the session graph

The checks of `Checks`, proved by evaluation, and what they say about AS paths that are walks
in the session graph ending at `edge0_0`.
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

theorem allRouters_ok : allRouters = true := by native_decide
theorem asnInjective_ok : asnInjective = true := by native_decide
theorem tierOfAsCheck_ok : tierOfAsCheck = true := by native_decide
theorem originCheck_ok : originCheck = true := by native_decide
theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem size_eq : network.size = 180 := by native_decide
theorem nR_eq : nR = 180 := by native_decide
theorem o_lt : o < network.size := by rw [size_eq]; decide

theorem routerCheck_of {i : Nat} (hi : i < nR) : routerCheck i = true := by
  have := allRouters_ok
  simp only [allRouters, List.all_eq_true, List.mem_range] at this
  exact this i hi

theorem R_eq {i : Nat} (hi : i < network.size) : R i = network.routers[i] := by
  simp [R, hi]

theorem links_eq {i : Nat} (hi : i < network.size) : links i = network.routers[i].bgpLinks := by
  simp [links, R_eq hi]

theorem lt_of_mem_links {i : Nat} {l : BgpLink} (hl : l ∈ links i) : i < nR := by
  refine Classical.byContradiction fun h => ?_
  have : R i = default := by
    simp only [R]
    rw [getElem!_neg]
    rw [nR] at h; exact h
  have hd : (default : Router).bgpLinks = #[] := rfl
  rw [links, this, hd] at hl
  simp at hl

theorem linkCheck_of {i : Nat} {l : BgpLink} (hl : l ∈ links i) : linkCheck i l = true := by
  have hi := lt_of_mem_links hl
  have := routerCheck_of hi
  simp only [routerCheck, Bool.and_eq_true] at this
  exact Array.all_eq_true'.mp this.2 l hl

structure LinkFacts (i : Nat) (l : BgpLink) : Prop where
  lt : l.sender < nR
  ne : l.sender ≠ i
  localAs : l.session.localAs = asn i
  remoteAs : l.session.remoteAs = asn l.sender
  ebgp : l.session.isEbgp = true
  imp : l.session.localEnd.af.importPolicy = none
  distLe : dist i ≤ dist l.sender + 1
  seq : dist l.sender + 1 = dist i → seqT i = seqT l.sender ++ [tierv l.sender]
  shape : exportShape (R l.sender).config l.session.reverse = true
  sendC : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  sendE : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  adv : l.session.reverse.advertiseInactive = true
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  addp : l.session.reverse.additionalPaths = false
  gen : l.session.reverse.localEnd.peer.generatedRoutes.isEmpty = true
  covers : coversB (R i) l.session.remoteIp = true
  uniq : ∀ l' ∈ links i, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender

theorem linkFacts {i : Nat} {l : BgpLink} (hl : l ∈ links i) : LinkFacts i l := by
  have h := linkCheck_of hl
  simp only [linkCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true', Bool.or_eq_true, Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h17⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun he => ?_, h9, h10, h11, h12, h13, h14, h15, h16, ?_⟩
  · rcases h8 with h8 | h8
    · exact absurd he h8
    · exact h8
  · intro l' hl' heq
    rcases h17 l' hl' with h | h
    · exact absurd heq h
    · exact h

structure RouterFacts (i : Nat) : Prop where
  index : (R i).index = i
  exp : (R i).config.exportBgpFromBgpRib = true
  keeps : (R i).config.keepsAttr = true
  ann : (R i).announcements = #[]
  ext : (R i).externalPeers = #[]
  bgp : ∃ p, (R i).bgp = some p ∧ p.aggregates = #[] ∧ p.multipathEbgp = false ∧
    p.multipathIbgp = false ∧ p.independentNetworkPolicy = none ∧
    (i ≠ o → noDstRedist (R i).config p = true)
  base : i ≠ o → ∀ c ∈ (R i).base, c.network ≠ FatTree.dst
  tier : tier (R i).config.hostname = some (tierv i)
  orig : i = o → seqT i = [] ∧ dist i = 0
  edge : tierv i = 0 → upThenDownB (seqT i ++ [0]) = true ∧ chainsCheck i = true

theorem routerFacts {i : Nat} (hi : i < nR) : RouterFacts i := by
  have h := routerCheck_of hi
  simp only [routerCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true', Bool.or_eq_true, Array.all_eq_true',
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, _⟩ := h
  refine ⟨h1, h3, h4, h5, h6, ?_, ?_, h14, ?_, ?_⟩
  · revert h12
    cases hp : (R i).bgp with
    | none => simp
    | some p =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff, Bool.or_eq_true,
        beq_iff_eq, Option.isNone_iff_eq_none]
      intro ⟨⟨⟨⟨ha, hm1⟩, hm2⟩, hind⟩, hr⟩
      exact ⟨p, rfl, ha, hm1, hm2, hind, fun hne => hr.resolve_left hne⟩
  · intro hne c hc
    rcases h13 with h | h
    · exact absurd h hne
    · have := h c hc
      simpa [dstB] using this
  · intro he
    rcases h15 with h | h
    · exact absurd he h
    · simpa using h
  · intro he
    rcases h16 with h | h
    · exact absurd he h
    · simpa using h

/-! ## Walks -/

/-- `p` is the AS path of a walk from router `i` to `edge0_0`: each segment is the AS of the
next router, a neighbor of the previous one. -/
def Walk : Nat → List AsSet → Prop
  | i, [] => i = o
  | i, s :: rest => ∃ l ∈ links i, s = AsSet.single (asn l.sender) ∧ Walk l.sender rest

theorem walk_len : ∀ (p : List AsSet) (i : Nat), Walk i p → dist i ≤ p.length
  | [], i, h => by
    simp only [Walk] at h
    subst h
    have := (routerFacts (i := o) (by rw [nR_eq]; decide)).orig rfl
    simp [this.2]
  | s :: rest, i, ⟨l, hl, _, hw⟩ => by
    have := walk_len rest _ hw
    have h2 := (linkFacts hl).distLe
    simp; omega

theorem walk_single : ∀ (p : List AsSet) (i : Nat), Walk i p → ∀ s ∈ p, s.confederation = false
  | [], _, _ => by simp
  | s :: rest, i, ⟨l, hl, hs, hw⟩ => by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [hs]; rfl
    · exact walk_single rest _ hw t ht

theorem length_of_walk {p : AsPath} {i : Nat} (h : Walk i p.toList) : p.length = p.toList.length := by
  unfold AsPath.length
  rw [Array.size_eq_length_toList, Array.toList_filter]
  rw [List.filter_eq_self.mpr]
  intro s hs
  simp [walk_single _ _ h s hs]

theorem walk_contains_o : ∀ (p : List AsSet) (i : Nat), Walk i p → i ≠ o →
    p.any (Bgp.AsSet.contains · (asn o)) = true
  | [], i, h, hne => absurd h hne
  | s :: rest, i, ⟨l, hl, hs, hw⟩, _ => by
    by_cases hj : l.sender = o
    · simp [hs, hj, Bgp.AsSet.contains, AsSet.single]
    · have := walk_contains_o rest _ hw hj
      simp only [List.any_cons, Bool.or_eq_true]
      exact Or.inr this

theorem asn_inj {i j : Nat} (hi : i < nR) (hj : j < nR) (h : asn i = asn j) : i = j := by
  have := asnInjective_ok
  simp only [asnInjective, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne,
    ne_eq, beq_iff_eq] at this
  rcases this i hi j hj with h' | h'
  · exact absurd h h'
  · exact h'

/-- The segments of a shortest walk are ASes of routers closer to `edge0_0`. -/
theorem walk_short : ∀ (p : List AsSet) (i : Nat), Walk i p → p.length = dist i →
    ∀ s ∈ p, ∃ k, k < nR ∧ s = AsSet.single (asn k) ∧ dist k < dist i
  | [], _, _, _ => by simp
  | s :: rest, i, ⟨l, hl, hs, hw⟩, hlen => by
    have f := linkFacts hl
    have h1 := walk_len rest _ hw
    simp only [List.length_cons] at hlen
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨l.sender, f.lt, hs, by omega⟩
    · obtain ⟨k, hk, hkt, hkd⟩ := walk_short rest _ hw (by have := f.distLe; omega) t ht
      exact ⟨k, hk, hkt, by omega⟩

theorem walk_not_contains {p : List AsSet} {j i : Nat} (hw : Walk j p) (hlen : p.length = dist j)
    (hi : i < nR) (hd : dist j < dist i) : p.any (Bgp.AsSet.contains · (asn i)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [List.any_eq_true] at h
  obtain ⟨s, hs, hc⟩ := h
  obtain ⟨k, hk, rfl, hkd⟩ := walk_short p j hw hlen s hs
  simp only [Bgp.AsSet.contains, AsSet.single] at hc
  have : asn i = asn k := by simpa using hc
  have := asn_inj hi hk this
  subst this
  omega

/-- The tier function of `pathTiers`. -/
def segTier (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => FatTree.tierOfAs network a
  | _, _ => none

theorem tierOfAs_asn {k : Nat} (hk : k < nR) : FatTree.tierOfAs network (asn k) = some (tierv k) := by
  have := tierOfAsCheck_ok
  simp only [tierOfAsCheck, List.all_eq_true, beq_iff_eq] at this
  rw [nR_eq, ← size_eq] at hk
  exact this ⟨k, hk⟩ (List.mem_finRange _)

theorem walk_tiers : ∀ (p : List AsSet) (i : Nat), Walk i p → p.length = dist i →
    p.reverse.mapM segTier = some (seqT i)
  | [], i, h, _ => by
    simp only [Walk] at h
    subst h
    have := (routerFacts (i := o) (by rw [nR_eq]; decide)).orig rfl
    simp [this.1]
  | s :: rest, i, ⟨l, hl, hs, hw⟩, hlen => by
    have f := linkFacts hl
    have h1 := walk_len rest _ hw
    have h2 := f.distLe
    simp only [List.length_cons] at hlen
    have hd : dist l.sender + 1 = dist i := by omega
    have ih := walk_tiers rest _ hw (by omega)
    rw [List.reverse_cons, List.mapM_append, ih, f.seq hd]
    simp [hs, segTier, AsSet.single, tierOfAs_asn f.lt]

end FatTree.Plain.K12.Sol
