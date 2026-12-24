import experiments.fattree.runs.trial.Unpack

/-! # One update of a router -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree Reasoning

theorem states_lt (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states; simp [hk]

/-- Every router keeps the destination's routes in `UU`. -/
abbrev Keeps (Y : Fin N.size → RouterState) : Prop := ∀ k : Fin N.size, KeepsBlock blk (UU k) (Y k)

theorem keeps_states {Y : Fin N.size → RouterState} (hY : Keeps Y) (k : Nat) :
    KeepsBlock blk (UU k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem update_step (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st :=
  update_ok N stepCheck i Y #[] (by simp)

theorem local_facts' (i : Fin N.size) :
    ∃ p, N.routers[i].bgp = some p ∧ LocalFacts i N.routers[i] p := local_facts i i.isLt

theorem index_eq (i : Fin N.size) : N.routers[i].index = i.val := by
  obtain ⟨p, _, F⟩ := local_facts i i.isLt
  exact F.index

theorem keeps_step {i : Fin N.size} {Y : Fin N.size → RouterState} (hY : Keeps Y) {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : KeepsBlock blk (UU i) st := by
  have := step_block (U := UU) (menu := menu) hst (blockCheck i) (keeps_states hY _)
    (by simp) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
    (fun l _ => keeps_states hY _)
  rwa [index_eq] at this

theorem keeps_update (i : Fin N.size) (Y : Fin N.size → RouterState) (hY : Keeps Y) :
    KeepsBlock blk (UU i) (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step i Y
  rw [heq]
  exact keeps_step hY hst

/-- The main RIB has been built from the router's base routes. -/
def W (v : Nat) (x : RouterState) : Prop := ∃ rest, x.main = mainRib (N.routers[v]!.base ++ rest)

theorem W_step {i : Fin N.size} {Y : Fin N.size → RouterState} {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : W i st := by
  obtain ⟨o, is, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  generalize Array.filter _ _ = E at hmain
  refine ⟨stat ++ gens ++ o.2.2.2.2 ++ is.2.2 ++ E, ?_⟩
  rw [hmain, getElem!_eq i.isLt]
  simp only [Array.append_assoc]
  rfl

theorem W_update (i : Fin N.size) (Y : Fin N.size → RouterState) : W i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step i Y
  rw [heq]
  exact W_step hst

theorem morePreferred_zero (a : Nat × Nat) : Rib.morePreferred a (0, 0) = false := by
  obtain ⟨a1, a2⟩ := a
  simp [Rib.morePreferred]

theorem mem_main_of_W {v : Nat} {x : RouterState} (hW : W v x) {c : Route}
    (hc : c ∈ N.routers[v]!.base) (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) :
    c ∈ mainRib (N.routers[v]!.base ++ hW.choose) := by
  refine mem_mainRib_of_min (Array.mem_append_left _ hc) hnr fun y _ _ _ => ?_
  have : Rib.mainPreference c = (0, 0) := by simp [Rib.mainPreference, ha, hm]
  rw [this]; exact morePreferred_zero _

theorem resolves {v : Nat} {x : RouterState} (hW : W v x) {z : Route} (h : resolvesB v z = true) :
    resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvesB at h
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at h
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_true, List.mem_range] at h
    obtain ⟨c, hc, ⟨⟨⟨⟨hnf, hnr⟩, ha⟩, hm⟩, len, hlen, hnet⟩⟩ := h
    simp only [beq_iff_eq] at ha hm
    simp only [beq_iff_eq] at hnet
    rw [hW.choose_spec]
    simp only [Bool.or_eq_true]
    right
    exact resolvable_mainRib (mem_main_of_W hW hc hnr ha hm) hnf _ hnet
  · rfl

theorem of_get? {u : Nat} {k : Router} (hk : N.routers[u]? = some k) :
    ∃ hu : u < N.size, N.routers[u] = k := by
  rcases Array.getElem?_eq_some_iff.mp hk with ⟨hu, h⟩
  exact ⟨hu, h⟩

/-- The router holds a shortest route for the destination, sends one, and holds no other. -/
def G (v : Nat) (x : RouterState) : Prop :=
  (∃ b ∈ x.bgpBest, b ∈ SS v ∧
    (b.bgp.map (·.receivedFrom) = some .self ∨ (Rib.ofRoutes x.main).isActive b = true)) ∧
  (∀ r ∈ x.bgpBest, r.network = dst → r ∈ SS v) ∧
  (∀ r ∈ x.main, r.network = dst → r ∈ SC v)

theorem blk_iff {n : Prefix} : blk n = true ↔ n = dst := by simp [blk]

theorem G_of_step {i : Fin N.size} {Y : Fin N.size → RouterState} (hY : Keeps Y) {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st)
    (hbest : ∀ r ∈ st.bgpBest, r.network = dst → r ∈ SS i)
    (hex : ∃ b ∈ st.bgpBest, b.network = dst) : G i st := by
  obtain ⟨p, hp, F⟩ := local_facts' i
  obtain ⟨others, hoth, hmain⟩ := step_main' (U := UU) (menu := menu) hst (blockCheck i)
    (keeps_states hY _) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
  rw [hp] at hmain
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [F.multipath]
  simp only [hexp] at hmain
  have hL : ∀ y ∈ N.routers[i].base ++ others ++ st.bgpBest.filter (!·.nonRouting),
      y.network = dst → y ∈ SC i := by
    intro y hy hyd
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · unfold SC CC; rw [getElem!_eq i.isLt]
      exact Array.mem_append_left _ (Array.mem_filter.mpr ⟨hy, by simp [hyd]⟩)
    · exact absurd (blk_iff.mpr hyd) (hoth y hy)
    · exact Array.mem_append_right _ (hbest y (Array.mem_filter.mp hy).1 hyd)
  refine ⟨?_, hbest, ?_⟩
  · obtain ⟨b, hb, hbd⟩ := hex
    have hbS := hbest b hb hbd
    refine ⟨b, hb, hbS, ?_⟩
    rcases F.keep b hbS with h | ⟨hnr, hmin⟩
    · exact Or.inl h
    · right
      rw [hmain]
      apply isActive_mainRib
      refine mem_mainRib_of_min
        (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩)) hnr ?_
      intro y hy hyn _
      exact hmin y (hL y hy (hyn.trans hbd)) (hyn.trans hbd)
  · intro r hr hrd
    rw [hmain] at hr
    exact hL r (mem_mainRib hr) hrd

theorem bgpBlock (i : Fin N.size) : bgpBlockB N blk UU menu N.routers[i] = true := by
  have h := blockCheck i
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at h
  exact h.2

theorem cands_fit {i : Fin N.size} {Y : Fin N.size → RouterState} (hY : Keeps Y) {p : BgpProcess}
    (hp : N.routers[i].bgp = some p) {oldMain : Rib} {cands : Array Route}
    (hc : N.routers[i].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[i].index)
      oldMain #[] = .ok cands) : Every (Fits blk (UU i)) cands := by
  have := bgpCandidates_block (U := UU) hp hc (bgpBlock i) (keeps_states hY _) (by simp)
    (fun l _ => keeps_states hY _)
  rwa [index_eq] at this

theorem cand_from {i : Fin N.size} {Y : Fin N.size → RouterState} {p : BgpProcess}
    (hp : N.routers[i].bgp = some p) {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (hc : N.routers[i].bgpCandidates N.routers p (N.states Y) old oldMain #[] = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ pol mech, ∃ x ∈ old.main, Bgp.redistribute N.routers[i].config p pol mech x = .ok (some y)) ∨
    (∃ l ∈ N.routers[i].bgpLinks, ∃ k, N.routers[l.sender]? = some k ∧ ∃ xs,
      k.exports (N.states Y l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute N.routers[i].config l.session x = .ok (some y)) := by
  obtain ⟨p', hp', F⟩ := local_facts' i
  rw [hp] at hp'
  cases hp'
  rcases bgpCandidates_from hc hy with h | ⟨a, ha, _⟩ | h | ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · exact Or.inl h
  · rw [F.ann] at ha; simp at ha
  · exact Or.inr h
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [F.aggs] at ha; simp at ha

theorem recv_in {r k : Router} {l : BgpLink} {ks : RouterState} {V : Array Route}
    (hb : Every (Fits blk V) ks.bgpBest) (hm : Every (Fits blk V) ks.main)
    (hadd : l.session.reverse.additionalPaths = false)
    (hgen : ∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true)
    {xs : Array Route} (hxs : k.exports ks l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs)
    {y : Route} (hy : Bgp.importRoute r.config l.session x = .ok (some y)) (hyd : y.network = dst) :
    ∃ x0 ∈ V, x0.network = dst ∧ y ∈ sendRoutes r l k x0 := by
  have hyb : blk y.network = true := blk_iff.mpr hyd
  have hxd : InBlock blk x := by
    show blk x.network = true; rw [← (importRoute_network hy).1]; exact hyb
  obtain ⟨x0, hx0, hx0b, h⟩ := exports_inBlock hxs hb hm hadd hgen hx hxd
  refine ⟨x0, hx0, blk_iff.mp hx0b, ?_⟩
  unfold sendRoutes impOpt optRoute
  rcases h with h | ⟨hnb, h⟩
  · simp [h, hy, hyb]
  · have h' : Bgp.exportMainRibRoute k.config l.session.reverse x0 (attrOf k) = .ok (some x) := h
    simp [h', hy, hyb, hnb]

theorem beats {st : Bgp.RibSettings} {s c : Route} (h : beatsB st s c = true) (igp arr : Route → Nat) :
    Bgp.comparePreference st igp arr c s < 0 ∧ Bgp.comparePreference st igp arr s c > 0 := by
  simp only [beatsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Bgp.comparePreference_eq_prefCmp st igp arr c s (by unfold hlocB at h1; intro hh; rw [hh] at h1; cases h1) (by omega)]; exact h3
  · rw [Bgp.comparePreference_eq_prefCmp st igp arr s c (by unfold hlocB at h2; intro hh; rw [hh] at h2; cases h2) (by omega)]; exact h4

end FatTree.Plain.K4.Sol
