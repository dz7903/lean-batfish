import LeanBatfishLib

/-! # Generic facts about one router's update used by the CB-graph -/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

theorem bestAt_network {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {p : Prefix}
    {x : Route} (h : bestAt st main old cands p = some x) : x.network = p :=
  (arrivalOrder_network (mem_keepBest (mem_bestPath h))).2

theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have h1 := bestAt_network hp
  have h2 := bestAt_network hq
  have : p = q := h1.symm.trans (hn.trans h2)
  subst this
  rw [hp] at hq
  exact Option.some.inj hq

theorem exposed_best {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  unfold exposed
  simp [h]

/-- Setting an element to one of the same network keeps the networks. -/
theorem set_networks {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hn : acc[i].network = r.network) :
    (∀ z ∈ acc, ∃ z' ∈ acc.set! i r, z'.network = z.network) ∧
      ∃ z' ∈ acc.set! i r, z'.network = r.network := by
  rw [Array.set!_eq_setIfInBounds]
  have hsz : (acc.setIfInBounds i r).size = acc.size := Array.size_setIfInBounds
  refine ⟨fun z hz => ?_, ⟨r, ?_, rfl⟩⟩
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
    by_cases hij : i = j
    · subst hij
      exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by omega, by rw [Array.getElem_setIfInBounds]; simp; omega⟩,
        hn.symm⟩
    · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by omega, by
        rw [Array.getElem_setIfInBounds]; simp [hij]; omega⟩, rfl⟩
  · exact Array.mem_iff_getElem.mpr ⟨i, by omega, by rw [Array.getElem_setIfInBounds]; simp; omega⟩

theorem foldl_networks {x : Route} (f : Array Route → Route → Array Route)
    (hf : ∀ acc a, (∀ z ∈ acc, ∃ z' ∈ f acc a, z'.network = z.network) ∧
      ∃ z' ∈ f acc a, z'.network = a.network) :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).2
      · exact Or.inl h
    · obtain ⟨z', hz', hz'n⟩ := (hf acc a).1 y hy
      exact Or.inr ⟨z', hz', hz'n.trans hyx⟩

/-- `localBest` keeps a route for each network it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_networks _ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨a, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    split
    · exact set_networks hlt hp.1
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hp.1⟩⟩

/-- A router sends, over a session without add-path, the export of each best path that is
active in its main RIB or that it originated (when it exports from its BGP RIB). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self) ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · rcases hkeep with ⟨h1, h2⟩ | hact
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTreeVF
