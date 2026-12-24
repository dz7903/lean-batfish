import LeanBatfishLib

/-!
# Lemmas about one router's update, for the CB-graph's roots and edges

Facts that hold of any router: the best path of a prefix is unique, locally originated routes
keep one route per prefix, a router sends its locally originated best paths even when they are
not active, and the routes of a main RIB are routing routes.
-/

namespace FatTree.Irregular.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- The BGP RIB selects at most one best path per prefix. -/
theorem best_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {x y : Route}
    (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (h : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp : x.network = p := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  have hyq : y.network = q := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have hpq : p = q := by rw [← hxp, ← hyq, h]
  subst hpq
  rw [hp] at hq
  exact Option.some.inj hq

/-- Locally originated routes keep a route for each prefix they are offered one for. -/
theorem localBest_nonempty (p : BgpProcess) (rs : Array Route) {z : Route} (hz : z ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hz' := Array.mem_toList_iff.mpr hz
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (∀ x ∈ l, (∃ w ∈ acc, w.network = x.network) ∨ True) →
      ∀ z, (z ∈ l ∨ ∃ w ∈ acc, w.network = z.network) →
      ∃ w ∈ l.foldl (fun acc r =>
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned ==
              (r.bgp.map (·.originMechanism)).getD .learned with
        | none => acc.push r
        | some i => if localBest.less p ((r.bgp.map (·.originMechanism)).getD .learned) r acc[i]!
            then acc.set! i r else acc) acc, w.network = z.network by
    exact h _ #[] (fun _ _ => Or.inr trivial) z (Or.inl hz')
  intro l
  induction l with
  | nil =>
    intro acc _ z hz
    rcases hz with hz | hz
    · cases hz
    · exact hz
  | cons a l ih =>
    intro acc _ z hz
    simp only [List.foldl_cons]
    apply ih _ (fun _ _ => Or.inr trivial) z
    -- After the step, every prefix that had a route still has one, and so does `a`'s.
    have hstep : ∀ y, (y = a ∨ ∃ w ∈ acc, w.network = y.network) →
        ∃ w ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned ==
              (a.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned) a acc[i]!
              then acc.set! i a else acc), w.network = y.network := by
      intro y hy
      split
      · rcases hy with rfl | ⟨w, hw, hwn⟩
        · exact ⟨y, Array.mem_push_self, rfl⟩
        · exact ⟨w, Array.mem_push_of_mem _ hw, hwn⟩
      · rename_i i hi
        have hiv := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, _⟩ := hiv
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        split
        · -- `a` replaces the route at `i`, of the same prefix.
          have hmem : a ∈ acc.set! i a := by
            simp only [Array.set!_eq_setIfInBounds]
            have hs : i < (acc.setIfInBounds i a).size := by simpa using hlt
            have h1 := Array.getElem_mem hs
            have h2 : (acc.setIfInBounds i a)[i]'hs = a := by simp
            rwa [h2] at h1
          rcases hy with rfl | ⟨w, hw, hwn⟩
          · exact ⟨y, hmem, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hw
            by_cases hji : j = i
            · subst hji
              exact ⟨a, hmem, by rw [← hwn, hpi.1]⟩
            · refine ⟨acc[j], ?_, hwn⟩
              simp only [Array.set!_eq_setIfInBounds]
              have hs : j < (acc.setIfInBounds i a).size := by simpa using hj
              have h1 := Array.getElem_mem hs
              have h2 : (acc.setIfInBounds i a)[j]'hs = acc[j] := by
                exact Array.getElem_setIfInBounds_ne hj (Ne.symm hji)
              rwa [h2] at h1
        · rcases hy with rfl | h
          · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
          · exact h
    rcases hz with hz | hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr (hstep z (Or.inl rfl))
      · exact Or.inl hz
    · exact Or.inr (hstep z (Or.inr hz))

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for export: one active in its main RIB, or one it originated itself when it exports from
its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self))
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
    have hk : (s.advertiseInactive ||
        (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
        Bgp.isReflectable r p.clientToClientReflection s ||
        (Rib.ofRoutes ks.main).isActive r) = true := by
      rcases hkeep with h | ⟨h1, h2⟩
      · simp [h]
      · simp [h1, h2]
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp only [hk, ite_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The routes of a main RIB are routing routes. -/
theorem mainRib_routing {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

end FatTree.Irregular.K20.Trial
