import LeanBatfishLib

/-!
# Lemmas about one update, not in the library
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

/-- The main RIB keeps a routing route of distance 0 and metric 0. -/
theorem mem_mainRib_of_min {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem set_keeps_network {acc : Array Route} {i : Nat} {r y : Route} (hy : y ∈ acc)
    (hi : ∀ h : i < acc.size, acc[i].network = r.network) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  simp only [Array.set!_eq_setIfInBounds]
  have hj' : j < (acc.setIfInBounds i r).size := by simpa using hj
  by_cases hji : i = j
  · subst hji
    refine ⟨r, Array.mem_iff_getElem.mpr ⟨i, hj', Array.getElem_setIfInBounds_self _⟩, (hi hj).symm⟩
  · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, hj', Array.getElem_setIfInBounds_ne hj hji⟩, rfl⟩

theorem foldl_cover {f : Array Route → Route → Array Route}
    (hkeep : ∀ acc r y, y ∈ acc → ∃ y' ∈ f acc r, y'.network = y.network)
    (hnew : ∀ acc r, ∃ y' ∈ f acc r, y'.network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (z : Route),
      (z ∈ l ∨ ∃ y ∈ acc, y.network = z.network) → ∃ y ∈ l.foldl f acc, y.network = z.network
  | [], acc, z, h => by simpa using h
  | r :: l, acc, z, h => by
    simp only [List.foldl_cons]
    apply foldl_cover hkeep hnew l (f acc r) z
    rcases h with h | ⟨y, hy, hyn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hnew acc z)
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := hkeep acc r y hy
      exact Or.inr ⟨y', hy', hn.trans hyn⟩

/-- Local origination keeps a route of each network it is offered. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_cover ?_ ?_ rs.toList #[] x (Or.inl (Array.mem_toList_iff.mpr hx))
  · intro acc r y hy
    dsimp only
    split
    · exact ⟨y, Array.mem_push.mpr (Or.inl hy), rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hnet : ∀ h : i < acc.size, acc[i].network = r.network := by
        intro h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.1
      split
      · exact set_keeps_network hy hnet
      · exact ⟨y, hy, rfl⟩
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push.mpr (Or.inr rfl), rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hnet : ∀ h : i < acc.size, acc[i].network = r.network := by
        intro h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.1
      split
      · obtain ⟨y', hy', hn⟩ := set_keeps_network (r := r) (Array.getElem_mem hlt) hnet
        exact ⟨y', hy', hn.trans (hnet hlt)⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hnet hlt⟩

/-- A router sends the export of a best path it originated, active or not, when it exports from
its BGP RIB (`exports_mem`, for locally originated routes). -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hexp : k.config.exportBgpFromBgpRib = true) {r : Route}
    (hr : r ∈ ks.bgpBest) (hself : r.bgp.map (·.receivedFrom) = some .self) {e : Route}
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
    · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Plain.K12.Sol
