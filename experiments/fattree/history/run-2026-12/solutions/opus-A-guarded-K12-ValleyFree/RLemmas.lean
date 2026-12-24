import LeanBatfishLib

/-! Router-level facts used by the liveness proof, generic in the network. -/

namespace LeanBatfish.Model

open Reasoning Policy

/-- `exports_mem`, for a best path that is active or that the router originated itself (and
exports from its BGP RIB). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true)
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
    · rcases hact with hact | hact
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp only [Bool.and_eq_true] at hact
        simp [hact.1, hact.2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The main RIB keeps a routing route that no routing route offered for its prefix is strictly
preferred to. -/
theorem mem_mainRib_of_min {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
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

theorem nonRouting_of_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

theorem foldl_cover (f : Array Route → Route → Array Route)
    (hf : ∀ acc r, (∀ z ∈ acc, ∃ y ∈ f acc r, y.network = z.network) ∧
      ∃ y ∈ f acc r, y.network = r.network) {x : Route} :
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

/-- `localBest` keeps a route for each network it is given one for. -/
theorem localBest_cover {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_cover _ (fun acc a => ?_) _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨a, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpr, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpr
    split
    · refine ⟨fun z hz => ?_, ⟨a, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        by_cases hij : i = j
        · subst hij
          exact ⟨a, by rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt, hpr.1.symm⟩
        · refine ⟨(acc.set! i a)[j]'(by simp [hj]), Array.getElem_mem _, ?_⟩
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.getElem_setIfInBounds_ne _ hij]
      · rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨acc[i], Array.getElem_mem _, hpr.1⟩⟩

end LeanBatfish.Model
