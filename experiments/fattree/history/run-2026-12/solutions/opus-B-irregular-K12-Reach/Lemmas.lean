import LeanBatfishLib

/-!
# Two facts about one router's update

* `localBest_network`: the locally originated routes the BGP RIB competes keep a route for each
  network originated;
* `exports_mem'`: `exports_mem`, for a best path that is active in the main RIB or originated by
  the router itself, when the router exports from its BGP RIB.
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model Reasoning Policy

/-- One step of `localBest` keeps a route of each network it had, and has one of the network of
the route it takes. -/
theorem localBest_step_network (p : BgpProcess) (acc : Array Route) (r : Route) :
    let mech := (r.bgp.map (·.originMechanism)).getD .learned
    let acc' := match acc.findIdx? fun o => o.network == r.network &&
        (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∀ w ∈ acc, ∃ w' ∈ acc', w'.network = w.network) ∧ ∃ w' ∈ acc', w'.network = r.network := by
  intro mech acc'
  simp only [acc']
  split
  · exact ⟨fun w hw => ⟨w, Array.mem_push_of_mem _ hw, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · refine ⟨fun w hw => ?_, ⟨r, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
        by_cases hij : i = j
        · subst hij
          exact ⟨r, by simp [Array.mem_iff_getElem]; exact ⟨i, by simpa using hlt, by simp⟩,
            hpi.1.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, by simp [Array.getElem_setIfInBounds_ne hj hij]⟩
      · rw [Array.mem_iff_getElem]
        exact ⟨i, by simpa using hlt, by simp⟩
    · exact ⟨fun w hw => ⟨w, hw, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx' := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ w ∈ acc, w.network = x.network) →
      ∃ w ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        w.network = x.network from this _ _ (Or.inl hx')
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
    obtain ⟨h1, h2⟩ := localBest_step_network p acc a
    rcases h with h | ⟨w, hw, hwn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr h2
      · exact Or.inl h
    · obtain ⟨w', hw', hwn'⟩ := h1 w hw
      exact Or.inr ⟨w', hw', hwn'.trans hwn⟩

/-- A router sends, over a session without add-path, the export of each best path that is
active in its main RIB or that it originated, when it exports from its BGP RIB. -/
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
  have hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true := by
    rcases hact with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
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
    · simp only [hkeep, ite_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Irregular.K12.Trial
