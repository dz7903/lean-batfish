import experiments.fattree.runs.trial.Facts

/-! Facts extracted from the checks, and walks of AS paths. -/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model
attribute [local irreducible] FatTree.Plain.K20.network

theorem allOk_parts : network.size = 500 ∧ (∀ i, i < 500 → routerOk i = true) ∧ UP e0 = true ∧
    VF e0 = true ∧
    (rt e0).base.any (fun b => !b.nonRouting && b.admin == 0 && b.metric == 0 &&
      b.network == FatTree.dst && b.protocol == .connected && !b.isBgpRoute) = true ∧
    ((List.range 500).map asnOf).Nodup := by
  have h := allOk_true
  simp only [allOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem e0_base : ∃ b ∈ (rt e0).base, b.nonRouting = false ∧ b.admin = 0 ∧ b.metric = 0 ∧
    b.network = FatTree.dst ∧ b.protocol = .connected ∧ b.isBgpRoute = false := by
  have h := allOk_parts.2.2.2.2.1
  simp only [Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨j, hj, h⟩ := h
  exact ⟨_, Array.getElem_mem hj, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem nodup_inj {f : Nat → Nat} : ∀ {l : List Nat}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l →
    f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, b, ha, hb, hf => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha2 <;> rcases List.mem_cons.mp hb with rfl | hb2
    · rfl
    · exact absurd (hf ▸ List.mem_map_of_mem hb2) h.1
    · exact absurd (hf.symm ▸ List.mem_map_of_mem ha2) h.1
    · exact nodup_inj h.2 ha2 hb2 hf

theorem asn_inj {a b : Nat} (ha : a < 500) (hb : b < 500) (h : asnOf a = asnOf b) : a = b := by
  have hn := allOk_parts.2.2.2.2.2
  have := nodup_inj hn (List.mem_range.mpr ha) (List.mem_range.mpr hb) h
  exact this

theorem size_eq : network.size = 500 := allOk_parts.1

theorem rt_eq (i : Fin network.size) : network.routers[i.val]'i.isLt = rt i.val := by
  exact (getElem!_pos network.routers i.val i.isLt).symm

structure RouterFacts (i : Nat) : Prop where
  index : (rt i).index = i
  ann : (rt i).announcements = #[]
  rib : (rt i).config.exportBgpFromBgpRib = true
  links : (rt i).bgpLinks ≠ #[]
  bgp : ∃ p, (rt i).bgp = some p ∧ p.aggregates = #[] ∧ p.independentNetworkPolicy = none ∧
    ∃ name pol l, p.redistributionPolicy = some name ∧ (rt i).config.routingPolicies.find? name = some pol ∧
      redistShape pol = some l ∧ (i ≠ e0 → ∀ a ∈ l, a.1.containsPrefix FatTree.dst = false) ∧
      (i = e0 → ∃ a b, l = [a, b] ∧ b.1.containsPrefix FatTree.dst = true ∧ b.2.contains .connected = false)
  linkOk : ∀ l ∈ (rt i).bgpLinks, linkOk i l = true
  tierAs : FatTree.tierOfAs network (asnOf i) = FatTree.tier (rt i).config.hostname
  tierSome : (FatTree.tier (rt i).config.hostname).isSome = true
  parent : i ≠ e0 → parents i ≠ []
  d0 : D i = 0 ↔ i = e0
  up : UP i = true → i ≠ e0 → ∀ k ∈ parents i, UP k = true ∧ tierN k ≤ tierN i
  vf : VF i = true → i ≠ e0 → ∀ k ∈ parents i, (tierN k < tierN i → UP k = true) ∧
    (¬ tierN k < tierN i → VF k = true)
  edge : FatTree.tier (rt i).config.hostname = some 0 → VF i = true

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem routerFacts {i : Nat} (hi : i < 500) : RouterFacts i := by
  have h := allOk_parts.2.1 i hi
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    Array.isEmpty_iff, Array.all_eq_true', List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hann⟩, hrib⟩, hlinks⟩, hbgp⟩, hlok⟩, htier⟩, hts⟩, hpar⟩, hd0⟩, hup⟩, hvf⟩, hedge⟩ := h
  refine ⟨hidx, hann, hrib, ?_, ?_, hlok, htier, hts, ?_, ?_, ?_, ?_, ?_⟩
  · intro he; rw [he] at hlinks; simp at hlinks
  · rcases hp : (rt i).bgp with _ | p
    · simp [hp] at hbgp
    simp only [hp, Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none] at hbgp
    obtain ⟨⟨hagg, hind⟩, hrest⟩ := hbgp
    refine ⟨p, rfl, hagg, hind, ?_⟩
    rcases hn : p.redistributionPolicy with _ | name
    · simp [hn] at hrest
    rcases hf : (rt i).config.routingPolicies.find? name with _ | pol
    · simp [hn, hf] at hrest
    rcases hs : redistShape pol with _ | l
    · simp [hn, hf, hs] at hrest
    simp only [hn, hf, hs, Option.bind_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at hrest
    refine ⟨name, pol, l, rfl, hf, hs, ?_, ?_⟩
    · intro hne a ha
      rcases hrest.1 with h | h
      · exact absurd h hne
      · simp only [List.all_eq_true, Bool.not_eq_true'] at h; exact h a ha
    · intro he
      rcases hrest.2 with h | h
      · exact absurd he h
      · split at h
        · rename_i a s ps
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact ⟨a, (s, ps), rfl, h.1, h.2⟩
        · simp at h
  · intro hne; rcases hpar with h | h
    · exact absurd h hne
    · simpa using h
  · constructor
    · intro h0; have := hd0; simp only [h0, beq_self_eq_true] at this
      exact (beq_iff_eq.mp this.symm)
    · intro he; have := hd0; subst he; simp only [beq_self_eq_true] at this; exact beq_iff_eq.mp this
  · intro hu hne k hk; rcases hup with (h | h) | h
    · rw [hu] at h; cases h
    · exact absurd h hne
    · exact h k hk
  · intro hv hne k hk; rcases hvf with (h | h) | h
    · rw [hv] at h; cases h
    · exact absurd h hne
    · have := h k hk; split at this
      · exact ⟨fun _ => this, fun h2 => absurd ‹_› h2⟩
      · exact ⟨fun h2 => absurd h2 ‹_›, fun _ => this⟩
  · intro h0; rcases hedge with h | h
    · rw [h0] at h; simp at h
    · exact h

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model
attribute [local irreducible] FatTree.Plain.K20.network

structure LinkFacts (i : Nat) (l : BgpLink) : Prop where
  sender : l.sender < 500
  ebgp : l.session.isEbgp = true
  localAs : l.session.localAs = asnOf i
  remoteAs : l.session.remoteAs = asnOf l.sender
  imp : l.session.localEnd.af.importPolicy = none
  addp : l.session.reverse.additionalPaths = false
  inact : l.session.reverse.advertiseInactive = true
  sc : l.session.remoteEnd.af.capabilities.sendCommunity = false
  sec : l.session.remoteEnd.af.capabilities.sendExtendedCommunity = false
  aro : l.session.remoteEnd.af.capabilities.allowRemoteAsOut = .always
  gen : l.session.remoteEnd.peer.generatedRoutes = #[]
  exp : ∃ pol, (rt l.sender).config.routingPolicies.find? l.session.remoteEnd.af.exportPolicy = some pol ∧
    isExportShape (rt l.sender).config pol = true
  kbgp : (rt l.sender).bgp.isSome = true
  krib : (rt l.sender).config.exportBgpFromBgpRib = true
  base : ∃ b ∈ (rt i).base, b.nonRouting = false ∧ b.nonForwarding = false ∧ b.admin = 0 ∧
    b.metric = 0 ∧ b.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩
  tri : D i ≤ D l.sender + 1
  uniq : ∀ l' ∈ (rt i).bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem linkFacts {i : Nat} (hi : i < 500) {l : BgpLink} (hl : l ∈ (rt i).bgpLinks) : LinkFacts i l := by
  have h := (routerFacts hi).linkOk l hl
  simp only [linkOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    Array.isEmpty_iff, Option.isNone_iff_eq_none, Array.any_eq_true, Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, he⟩, hla⟩, hra⟩, himp⟩, hadd⟩, hin⟩, hsc⟩, hsec⟩, haro⟩, hgen⟩, hexp⟩, hkb⟩, hkr⟩, hbase⟩, htri⟩, huniq⟩ := h
  refine ⟨hs, he, hla, hra, himp, hadd, hin, hsc, hsec, haro, hgen, ?_, hkb, hkr, ?_, htri, ?_⟩
  · split at hexp
    · exact ⟨_, ‹_›, hexp⟩
    · cases hexp
  · obtain ⟨j, hj, hb⟩ := hbase
    exact ⟨_, Array.getElem_mem hj, hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩
  · intro l' hl' heq
    have := huniq l' hl'
    simpa [heq] using this

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model
attribute [local irreducible] FatTree.Plain.K20.network

/-- The AS path, as a list of segments from the neighbor back to the origin, follows links
from `i` back to `e0`. -/
def Walk : Nat → List AsSet → Prop
  | i, [] => i = e0
  | i, s :: rest => ∃ l ∈ (rt i).bgpLinks, segAs s = some (asnOf l.sender) ∧ Walk l.sender rest

theorem e0_lt : e0 < 500 := by decide

theorem D_e0 : D e0 = 0 := (routerFacts e0_lt).d0.2 rfl

theorem walk_len : ∀ (p : List AsSet) (i : Nat), i < 500 → Walk i p → D i ≤ p.length
  | [], i, _, h => by
      simp only [Walk] at h; subst h; simp [D_e0]
  | s :: rest, i, hi, ⟨l, hl, _, hw⟩ => by
      have lf := linkFacts hi hl
      have := walk_len rest l.sender lf.sender hw
      have := lf.tri
      simp only [List.length_cons]; omega

theorem walk_e0 : ∀ (p : List AsSet) (i : Nat), Walk i p → p ≠ [] → ∃ s ∈ p, segAs s = some (asnOf e0)
  | [], _, _, h => absurd rfl h
  | s :: rest, i, ⟨l, hl, hs, hw⟩, _ => by
      cases rest with
      | nil =>
        simp only [Walk] at hw
        exact ⟨s, by simp, hw ▸ hs⟩
      | cons s' r' =>
        obtain ⟨t, ht, h⟩ := walk_e0 _ _ hw (by simp)
        exact ⟨t, List.mem_cons_of_mem _ ht, h⟩

/-- The function `pathTiers` maps over the segments. -/
def tf (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => FatTree.tierOfAs network a
  | _, _ => none

theorem tf_of_segAs {s : AsSet} {a : Nat} (h : segAs s = some a) : tf s = FatTree.tierOfAs network a := by
  unfold segAs at h; unfold tf
  split at h
  · rename_i a' h1 h2; simp only [Option.some.injEq] at h; subst h; simp [h1, h2]
  · cases h

theorem tier_eq {k : Nat} (hk : k < 500) : FatTree.tierOfAs network (asnOf k) = some (tierN k) := by
  have rf := routerFacts hk
  rw [rf.tierAs]; unfold tierN
  have := rf.tierSome
  cases h : FatTree.tier (rt k).config.hostname with
  | none => rw [h] at this; cases this
  | some t => rfl

theorem pairwise_snoc {R : Nat → Nat → Prop} {l : List Nat} {x : Nat} :
    (l ++ [x]).Pairwise R ↔ l.Pairwise R ∧ ∀ a ∈ l, R a x := by
  simp [List.pairwise_append]

theorem walk_tiers : ∀ (p : List AsSet) (i : Nat), i < 500 → Walk i p → p.length = D i →
    ∃ ts, p.reverse.mapM tf = some ts ∧ (UP i = true → (ts ++ [tierN i]).Pairwise (· ≤ ·)) ∧
      (VF i = true → FatTree.UpThenDown (ts ++ [tierN i]))
  | [], i, _, h, _ => by
      refine ⟨[], rfl, fun _ => by simp, fun _ => ⟨[tierN i], [], by simp, by simp, by simp⟩⟩
  | s :: rest, i, hi, ⟨l, hl, hs, hw⟩, hlen => by
      have lf := linkFacts hi hl
      have rf := routerFacts hi
      have hk := lf.sender
      have h1 := walk_len rest l.sender hk hw
      have h2 := lf.tri
      simp only [List.length_cons] at hlen
      have hpar : l.sender ∈ parents i := by
        unfold parents
        simp only [List.mem_filter, List.mem_map, beq_iff_eq]
        exact ⟨⟨l, Array.mem_toList_iff.mpr hl, rfl⟩, by omega⟩
      have hne : i ≠ e0 := by
        intro he; subst he; rw [D_e0] at hlen; omega
      obtain ⟨ts, hts, hup, hvf⟩ := walk_tiers rest l.sender hk hw (by omega)
      refine ⟨ts ++ [tierN l.sender], ?_, ?_, ?_⟩
      · simp only [List.reverse_cons, List.mapM_append, hts, List.mapM_cons, List.mapM_nil,
          tf_of_segAs hs, tier_eq hk]
        rfl
      · intro hu
        obtain ⟨huk, hle⟩ := rf.up hu hne _ hpar
        have hA := hup huk
        refine pairwise_snoc.mpr ⟨hA, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact Nat.le_trans ((pairwise_snoc.mp hA).2 a ha) hle
        · simp at ha; omega
      · intro hv
        obtain ⟨hlt, hge⟩ := rf.vf hv hne _ hpar
        by_cases hc : tierN l.sender < tierN i
        · have hA := hup (hlt hc)
          refine ⟨ts ++ [tierN l.sender] ++ [tierN i], [], by simp, ?_, by simp⟩
          refine pairwise_snoc.mpr ⟨hA, fun a ha => ?_⟩
          rcases List.mem_append.mp ha with ha | ha
          · exact Nat.le_trans ((pairwise_snoc.mp hA).2 a ha) (Nat.le_of_lt hc)
          · simp at ha; omega
        · obtain ⟨up, down, heq, hup', hdown⟩ := hvf (hge hc)
          rcases List.eq_nil_or_concat down with hd | ⟨d', x, hd⟩
          · subst hd
            refine ⟨up, [tierN i], ?_, hup', by simp⟩
            rw [heq]; simp
          · subst hd
            have hx : x = tierN l.sender := by
              have := congrArg List.getLast? heq
              simp at this
              exact this.symm
            subst hx
            refine ⟨up, d' ++ [tierN l.sender] ++ [tierN i], ?_, hup', ?_⟩
            · rw [heq]; simp
            · rw [List.concat_eq_append] at hdown
              refine pairwise_snoc.mpr ⟨hdown, fun a ha => ?_⟩
              rcases List.mem_append.mp ha with ha | ha
              · exact Nat.le_trans (Nat.le_of_not_lt hc) ((pairwise_snoc.mp hdown).2 a ha)
              · simp at ha; omega

end FatTree.Plain.K20.Sol
