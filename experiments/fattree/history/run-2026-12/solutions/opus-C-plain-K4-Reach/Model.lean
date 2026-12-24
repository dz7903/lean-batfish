import experiments.fattree.runs.trial.Step

/-!
# Two facts about the model that the library does not state

* `localBest` keeps a route of each prefix it is given one for;
* a router sends, over a session without add-path, the export of each of its best paths that it
  originated itself, when it exports from its BGP RIB (`exportBgpFromBgpRib`).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- One step of `localBest` keeps a route of each prefix it had, and adds one of the new
route's prefix. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let f := fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∃ y ∈ f acc r, y.network = r.network) ∧
      ∀ x ∈ acc, ∃ y ∈ f acc r, y.network = x.network := by
  intro f
  simp only [f]
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun x hx => ⟨x, Array.mem_push_of_mem _ hx, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
    split
    · refine ⟨⟨r, ?_, rfl⟩, fun x hx => ?_⟩
      · rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, hpi.1.symm⟩
          rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
        · refine ⟨acc[j], ?_, rfl⟩
          rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, Array.getElem_setIfInBounds_ne hj hij⟩
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hpi.1⟩, fun x hx => ⟨x, hx, rfl⟩⟩

/-- **`localBest` keeps a route of each prefix.** -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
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
  | cons a l ih =>
    intro acc h
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (localBest_step p acc x).1
      · exact Or.inl h
    · obtain ⟨y', hy', hyy⟩ := (localBest_step p acc a).2 y hy
      exact Or.inr ⟨y', hy', hyy.trans hyx⟩

/-- A router that exports from its BGP RIB sends, over a session without add-path, the export
of each best path it originated itself. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hexp : k.config.exportBgpFromBgpRib = true)
    {r : Route} (hr : r ∈ ks.bgpBest) (hself : (r.bgp.map (·.receivedFrom)) = some .self)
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
    · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Plain.K4.Sol
