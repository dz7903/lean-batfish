import LeanBatfishLib

/-!
# Facts about routes, for the liveness argument
-/

namespace LeanBatfish.Model

open Reasoning

/-- The main RIB keeps a routing route that no routing route for its prefix beats. -/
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
  · exact Or.inr (hmin y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-- A route of distance 0 and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs :=
  mem_mainRib_of_min hs hnr fun y _ _ _ => by
    simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem set_keeps_network {acc : Array Route} {i : Nat} {r : Route}
    (hnet : ∀ h : i < acc.size, acc[i].network = r.network) {q : Prefix}
    (h : ∃ y ∈ acc, y.network = q) : ∃ y ∈ acc.set! i r, y.network = q := by
  obtain ⟨y, hy, hq⟩ := h
  obtain ⟨m, hm, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases him : i = m
  · subst him
    refine ⟨r, ?_, by rw [← hnet hm]; exact hq⟩
    rw [Array.set!_eq_setIfInBounds]
    exact Array.mem_setIfInBounds hm
  · refine ⟨acc[m], ?_, hq⟩
    rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
    exact ⟨m, by simpa using hm, Array.getElem_setIfInBounds_ne hm him⟩

/-- Locally originated routes keep a route for each of their prefixes. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    by_cases hxa : x ∈ as
    · exact Or.inl hxa
    right
    have h' : (∃ y ∈ acc, y.network = x.network) ∨ a.network = x.network := by
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr rfl
        · exact absurd h hxa
      · exact Or.inl h
    try dsimp only
    split
    · rcases h' with ⟨y, hy, hq⟩ | hq
      · exact ⟨y, Array.mem_push_of_mem _ hy, hq⟩
      · exact ⟨a, by simp, hq⟩
    · rename_i i hi
      have hnet : ∀ h : i < acc.size, acc[i].network = a.network := by
        intro h
        have := Array.of_findIdx?_eq_some hi
        rw [Array.getElem?_eq_getElem h] at this
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact this.1
      split
      · rcases h' with h' | hq
        · exact set_keeps_network hnet h'
        · have hi' : i < acc.size := by
            obtain ⟨h, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
            exact h
          refine ⟨a, ?_, hq⟩
          rw [Array.set!_eq_setIfInBounds]
          exact Array.mem_setIfInBounds hi'
      · rcases h' with h' | hq
        · exact h'
        · have hi' : i < acc.size := by
            obtain ⟨h, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
            exact h
          exact ⟨acc[i], Array.getElem_mem hi', by rw [hnet hi', hq]⟩

/-- A router sends, over a session without add-path, the export of each best path it keeps:
active in its main RIB, or its own when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
    {e : Route}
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
    · rcases hkeep with hact | ⟨hb, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hb, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end LeanBatfish.Model
