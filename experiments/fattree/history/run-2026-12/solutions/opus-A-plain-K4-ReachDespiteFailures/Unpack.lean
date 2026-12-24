import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Block0
import experiments.fattree.runs.trial.Block1
import experiments.fattree.runs.trial.Block2
import experiments.fattree.runs.trial.Block3

/-! # The checks, as propositions -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model FatTree

theorem local_of (i : Nat) (hi : i < N.size) : routerLocalB i = true := by
  have := allLocal
  unfold allLocalB at this
  exact List.all_eq_true.mp this i (List.mem_range.mpr hi)

theorem block_of (i : Nat) (hi : i < N.size) : blockB i = true := by
  rw [size_eq] at hi
  have h5 : i = 5 * (i / 5) + i % 5 := by omega
  have hj : i % 5 ∈ List.range 5 := List.mem_range.mpr (by omega)
  have : i / 5 = 0 ∨ i / 5 = 1 ∨ i / 5 = 2 ∨ i / 5 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] at h5 <;> rw [h5]
  · exact List.all_eq_true.mp block0 _ hj
  · exact List.all_eq_true.mp block1 _ hj
  · exact List.all_eq_true.mp block2 _ hj
  · exact List.all_eq_true.mp block3 _ hj

theorem blockCheck (i : Fin N.size) : N.blockRouterCheck blk UU menu N.routers[i] = true := by
  have h := block_of i.val i.isLt
  unfold blockB at h
  rw [Array.getElem?_eq_getElem i.isLt] at h
  exact h

structure LocalFacts (i : Nat) (r : Router) (p : BgpProcess) : Prop where
  index : r.index = i
  ann : r.announcements = #[]
  fromRib : r.config.exportBgpFromBgpRib = true
  aggMain : r.config.generateBgpAggregatesFromMainRib = false
  links : ∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧
    (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
    ∃ k, N.routers[l.sender]? = some k
  aggs : p.aggregates = #[]
  multipath : (Bgp.ribSettings p).multipath = false
  dom : ∀ s ∈ SS i, ∀ c ∈ UU i, c.network = dst → c ∉ SS i → beatsB (Bgp.ribSettings p) s c = true
  keep : ∀ s ∈ SS i, s.bgp.map (·.receivedFrom) = some .self ∨
    (s.nonRouting = false ∧ ∀ c ∈ SC i, c.network = dst →
      Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference s) = false)

theorem local_facts (i : Nat) (hi : i < N.size) :
    ∃ p, N.routers[i].bgp = some p ∧ LocalFacts i N.routers[i] p := by
  have h := local_of i hi
  unfold routerLocalB at h
  rw [Array.getElem?_eq_getElem hi] at h
  simp only at h
  generalize N.routers[i] = r at h ⊢
  cases hp : r.bgp with
  | none => rw [hp] at h; simp at h
  | some p =>
    rw [hp] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Array.all_eq_true',
      Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists,
      Array.contains_iff_mem, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hidx, hann⟩, hrib⟩, hlinks⟩, hagg⟩, ⟨⟨hagg2, hmp⟩, hdom⟩, hkeep⟩ := h
    refine ⟨p, rfl, ⟨hidx, hann, hrib, hagg, ?_, hagg2, hmp, ?_, ?_⟩⟩
    · intro l hl
      obtain ⟨⟨h1, h2⟩, h3⟩ := hlinks l hl
      exact ⟨h1, h2, h3⟩
    · intro s hs c hc hcd hcs
      rcases hdom s hs c hc with (h | h) | h
      · exact absurd hcd h
      · exact absurd h hcs
      · exact h
    · intro s hs
      rcases hkeep s hs with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, fun c hc hcd => ?_⟩
        rcases h2 c hc with h | h
        · exact absurd hcd h
        · exact h

theorem getElem!_eq {v : Nat} (hv : v < N.size) : N.routers[v]! = N.routers[v] :=
  getElem!_pos N.routers v hv

structure LinkFacts (v : Nat) (l : BgpLink) (k : Router) : Prop where
  notRoot : v ≠ root
  addPath : l.session.reverse.additionalPaths = false
  gen : ∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true
  allBgp : ∀ x ∈ UU v, x.network = dst → x.isBgpRoute = true
  transfer : ∀ l' ∈ N.routers[v]!.bgpLinks, l'.sender = l.sender → ∀ x ∈ SC l.sender,
    ∀ y ∈ sendRoutes N.routers[v]! l' k x, y ∈ SS v
  send : ∀ b ∈ SS l.sender, ∃ e z, Bgp.exportRoute k.config l.session.reverse b = .ok (some e) ∧
    Bgp.importRoute N.routers[v]!.config l.session e = .ok (some z) ∧ resolvesB v z = true ∧
    rfDistinct v l.sender z = true

theorem link_facts (v : Nat) (hv : v < N.size) (l : BgpLink) (hl : l ∈ N.routers[v].bgpLinks)
    (hd : dist l.sender + 1 = dist v) :
    ∃ k, N.routers[l.sender]? = some k ∧ LinkFacts v l k := by
  have h := allLinks
  unfold allLinksB at h
  have h := List.all_eq_true.mp h v (List.mem_range.mpr hv)
  rw [getElem!_eq hv] at h
  have h := Array.all_eq_true'.mp h l hl
  simp only [hd, bne_self_eq_false, Bool.false_or] at h
  unfold linkGood at h
  simp only at h
  rw [Array.getElem?_eq_getElem hv] at h
  split at h
  · rename_i r k hr hk
    simp only [Option.some.injEq] at hr
    subst hr
    refine ⟨k, hk, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Array.all_eq_true',
      Bool.or_eq_true, Array.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨hroot, hadd⟩, hgen⟩, hbgp⟩, htr⟩, hsend⟩ := h
    refine ⟨hroot, hadd, hgen, ?_, ?_, ?_⟩
    · intro x hx hxd
      rcases hbgp x hx with h | h
      · exact absurd hxd h
      · exact h
    · intro l' hl' hs x hx y hy
      rw [getElem!_eq hv] at hl' hy
      rcases htr l' hl' with h | h
      · exact absurd hs h
      · exact h x hx y hy
    · intro b hb
      have := hsend b hb
      rw [getElem!_eq hv]
      split at this
      · rename_i e he
        split at this
        · rename_i z hz
          simp only [Bool.and_eq_true] at this
          exact ⟨e, z, he, hz, this.1, this.2⟩
        · cases this
      · cases this
  · cases h

end FatTree.Plain.K4.Sol
