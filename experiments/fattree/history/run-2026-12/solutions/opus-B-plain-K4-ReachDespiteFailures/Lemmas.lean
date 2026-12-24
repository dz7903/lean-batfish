import experiments.fattree.runs.trial.Defs

/-!
# Generic facts about one router's update, used by the CB-graph
-/

namespace FatTree.Plain.K4.CB

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- The main RIB keeps a routing route that no other routing route of its prefix beats. -/
theorem mem_mainRib_of_min {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    exact hmin y hy hyn (by simpa using hynr)
  · exact Or.inl hyn

/-- Replacing an element by one of the same network keeps a route of each network. -/
theorem cover_set {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hnet : acc[i].network = r.network) {y : Route} (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  by_cases hji : j = i
  · subst hji
    refine ⟨r, ?_, hnet.symm⟩
    simp only [Array.set!_eq_setIfInBounds]
    exact Array.mem_setIfInBounds hi
  · refine ⟨acc[j], ?_, rfl⟩
    simp only [Array.set!_eq_setIfInBounds]
    have hj' : j < (acc.setIfInBounds i r).size := by simpa using hj
    have : (acc.setIfInBounds i r)[j] = acc[j] := by
      rw [Array.getElem_setIfInBounds]; simp [Ne.symm hji]; exact hj
    rw [← this]; exact Array.getElem_mem hj'

/-- A fold whose steps keep a route of each network they had, and add one of the element's. -/
theorem cover_foldl {α : Type} (f : Array Route → Route → Array Route)
    (hf : ∀ acc a, (∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) ∧
      ∃ y' ∈ f acc a, y'.network = a.network) {x : Route} :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).2
      · exact Or.inl h
    · obtain ⟨y', hy', hyy⟩ := (hf acc a).1 y hy
      exact Or.inr ⟨y', hy', hyy.trans hyx⟩

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_cover {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine cover_foldl (α := Unit) _ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨a, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    split
    · refine ⟨fun y hy => cover_set hlt hnet hy, ?_⟩
      obtain ⟨y', h1, h2⟩ := cover_set hlt hnet (Array.getElem_mem hlt)
      exact ⟨y', h1, h2.trans hnet⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hnet⟩⟩
/-- A router sends, over a session without add-path, the export of each best path it keeps:
active in its main RIB, or originated by itself on a router that exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · rcases hact with hact | ⟨h1, h2⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- What `recvFrom` collects. -/
theorem mem_recvFrom {N : Network} {r : Router} {l : BgpLink} {S : Array Route} {k : Router}
    (hk : N.routers[l.sender]? = some k) {x : Route} (hx : x ∈ S) (hb : blk x.network = true)
    {e : Route}
    (he : Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∨
      (x.isBgpRoute = false ∧ Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?) = .ok (some e)))
    {y : Route} (hy : Bgp.importRoute r.config l.session e = .ok (some y)) :
    y ∈ recvFrom N r l S := by
  unfold recvFrom
  rw [hk]
  simp only [Array.mem_flatMap]
  refine ⟨x, Array.mem_filter.mpr ⟨hx, hb⟩, e, ?_, by simp [okSome, hy]⟩
  rcases he with he | ⟨hnb, he⟩
  · exact Array.mem_append_left _ (by simp [okSome, he])
  · exact Array.mem_append_right _ (by simp [okSome, he, hnb])

end FatTree.Plain.K4.CB
