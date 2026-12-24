import LeanBatfishLib

/-! General facts about updates, used by the proof. -/

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- A routing route with distance and metric 0 is in the main RIB built from routes that hold
it. -/
theorem mem_mainRib_of_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A route without BGP attributes is not exported. -/
theorem exportRoute_bgp_none {c : Configuration} {s : Bgp.Session} {r : Route} (h : r.bgp = none) :
    Bgp.exportRoute c s r = .ok none := by
  simp [Bgp.exportRoute, Bgp.preExport, h, pure, Except.pure]

/-- A router sends, over a session that advertises inactive routes and has no add-path, the
export of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A fold whose steps keep every network and add the new route's keeps a route of each
network of the list. -/
theorem foldl_keeps_network (f : Array Route → Route → Array Route)
    (hf : ∀ acc a N, ((∃ y ∈ acc, y.network = N) ∨ a.network = N) → ∃ y ∈ f acc a, y.network = N) :
    ∀ (l : List Route) (acc : Array Route) (x : Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc x h; simpa using h
  | cons a as ih =>
    intro acc x h
    simp only [List.foldl_cons]
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ _ (Or.inr (hf acc x _ (Or.inr rfl)))
      · exact ih _ _ (Or.inl h)
    · exact ih _ _ (Or.inr (hf acc a _ (Or.inl h)))

/-- Choosing among locally originated routes keeps a route of each network. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keeps_network _ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a N hN
  simp only []
  split
  · rcases hN with ⟨y, hy, hyN⟩ | haN
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyN⟩
    · exact ⟨a, Array.mem_push_self, haN⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · rcases hN with ⟨y, hy, hyN⟩ | haN
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hji : j = i
        · subst hji
          refine ⟨a, ?_, by rw [← hyN, hpi.1]⟩
          have hm := Array.getElem_mem (xs := acc.set j a hj) (i := j) (by simp [hj])
          simpa [Array.set!, Array.setIfInBounds, hj] using hm
        · refine ⟨acc[j], ?_, hyN⟩
          have : (acc.set! i a)[j]'(by simpa [Array.set!] using hj) = acc[j] := by
            simp only [Array.set!]
            rw [Array.getElem_setIfInBounds]
            all_goals simp [Ne.symm hji, hj]
          rw [← this]
          exact Array.getElem_mem _
      · have hm := Array.getElem_mem (xs := acc.set i a hlt) (i := i) (by simp [hlt])
        exact ⟨a, by simpa [Array.set!, Array.setIfInBounds, hlt] using hm, haN⟩
    · rcases hN with ⟨y, hy, hyN⟩ | haN
      · exact ⟨y, hy, hyN⟩
      · exact ⟨acc[i], Array.getElem_mem _, by rw [hpi.1]; exact haN⟩


end FatTree.Plain.K12.Trial
