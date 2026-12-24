import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Transfer

/-! The computed checks, unpacked into facts. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model

theorem size_eq : network.size = 2000 := by native_decide

theorem getElem!_eq {i : Nat} (h : i < network.size) : network.routers[i]! = network.routers[i] := by
  simp [getElem!_pos, h]

theorem oIdx_lt : oIdx < network.size := by native_decide
theorem dist_o : dist oIdx = 0 := by native_decide
theorem tier_o : tierN oIdx = some 0 := by native_decide
theorem oCheck_true : oCheck = true := by native_decide
theorem routers_ok : (List.range network.size).all (fun i => routerCheck i network.routers[i]!) = true := by
  native_decide

theorem rc {i : Nat} (hi : i < network.size) : routerCheck i network.routers[i] = true := by
  have h := routers_ok
  simp only [List.all_eq_true, List.mem_range] at h
  have := h i hi
  rwa [getElem!_eq hi] at this

/-- The facts about one router. -/
structure RFacts (i : Nat) (r : Router) : Prop where
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false ∧
    p.independentNetworkPolicy = none
  ann : r.announcements = #[]
  fromRib : r.config.exportBgpFromBgpRib = true
  ospf : r.ospf = none
  isis : r.isis = none
  stat : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  index : r.index = i
  base : i ≠ oIdx → ∀ y ∈ r.base, y.network ≠ dst
  links : ∀ l ∈ r.bgpLinks, linkCheck i r l = true
  t1 : dist i = 1 → tierN i = some 1
  t3 : dist i = 3 → tierN i = some 1
  edge : tierN i = some 0 → i ≠ oIdx → dist i = 2 ∨ dist i = 4
  tierAs : tierOfAs network (asNum i) = tierN i

theorem rfacts {i : Nat} (hi : i < network.size) : RFacts i network.routers[i] := by
  have h := rc hi
  unfold routerCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Array.all_eq_true', Bool.not_eq_true', and_assoc] at h
  obtain ⟨hb, ha, hr, ho, hi', hs, hg, hx, hbase, hl, h1, h3, he, hta⟩ := h
  refine ⟨?_, ha, hr, ho, hi', hs, hg, hx, ?_, hl, ?_, ?_, ?_, hta⟩
  · split at hb
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true', Option.isNone_iff_eq_none] at hb
      exact ⟨p, hp, hb.1.1, hb.1.2, hb.2⟩
    · cases hb
  · intro hne y hy
    rcases hbase with hbase | hbase
    · exact absurd hbase hne
    · exact hbase y hy
  · intro hd; rcases h1 with h1 | h1
    · exact absurd hd h1
    · exact h1
  · intro hd; rcases h3 with h3 | h3
    · exact absurd hd h3
    · exact h3
  · intro ht hne
    rcases he with ((he | he) | he) | he
    · exact absurd ht he
    · exact absurd he hne
    · exact Or.inl he
    · exact Or.inr he

/-- The facts about one session. -/
structure LFacts (i : Nat) (r : Router) (l : BgpLink) : Prop where
  lt : l.sender < network.size
  ne : l.sender ≠ i
  ebgp : l.session.isEbgp = true
  localAs : l.session.localAs = asNum i
  remoteAs : l.session.remoteAs = asNum l.sender
  imp : l.session.localEnd.af.importPolicy = none
  addPath : l.session.reverse.additionalPaths = false
  adv : l.session.reverse.advertiseInactive = true
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  sc : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  sx : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  pol : ∃ P, (network.routers[l.sender]!).config.routingPolicies.find?
      l.session.reverse.localEnd.af.exportPolicy = some P ∧
    expShape (network.routers[l.sender]!).config P.statements = true
  hdist : dist i ≤ dist l.sender + 1
  conn : ∃ y ∈ r.base, y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧ y.nonRouting = false
  uniq : ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender
  t2 : dist i = 3 → dist l.sender = 2 → tierN l.sender = some 2

theorem lfacts {i : Nat} {r : Router} {l : BgpLink} (h : linkCheck i r l = true) : LFacts i r l := by
  unfold linkCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Array.all_eq_true', Bool.not_eq_true', decide_eq_true_eq,
    Array.any_eq_true', and_assoc] at h
  obtain ⟨hlt, hne, he, hla, hra, himp, hap, hadv, hgen, hsc, hsx, hmode, _, hpol, hd, hconn, huniq, ht2⟩ := h
  refine ⟨hlt, hne, he, hla, hra, himp, hap, hadv, hgen, hsc, hsx, hmode, ?_, hd, ?_, ?_, ?_⟩
  · split at hpol
    · rename_i P hP
      exact ⟨P, hP, hpol⟩
    · cases hpol
  · obtain ⟨y, hy, h1⟩ := hconn
    exact ⟨y, hy, h1.1, h1.2⟩
  · intro l' hl' heq
    rcases huniq l' hl' with h | h
    · exact absurd heq h
    · exact h
  · intro h3 h2
    rcases ht2 with (h | h) | h
    · exact absurd h3 h
    · exact absurd h2 h
    · exact h

end FatTree.Plain.K40.Proof
