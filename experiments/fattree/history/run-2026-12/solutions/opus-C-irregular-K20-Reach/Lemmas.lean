import LeanBatfishLib

/-!
# Facts about one router's update, for the CB-graph of `reach`
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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

theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let acc' := (fun acc r =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc r
    (∀ q, (∃ y ∈ acc, y.network = q) → ∃ y ∈ acc', y.network = q) ∧
      ∃ y ∈ acc', y.network = r.network := by
  intro acc'
  simp only [acc']
  split
  · refine ⟨fun q ⟨y, hy, hq⟩ => ⟨y, Array.mem_push_of_mem _ hy, hq⟩, r, by simp, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    split
    · refine ⟨fun q ⟨y, hy, hq⟩ => ?_, r, ?_, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hij : i = j
        · subst hij
          exact ⟨r, by simpa using Array.mem_setIfInBounds hlt, hp.1 ▸ hq⟩
        · refine ⟨acc[j], ?_, hq⟩
          rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, by rw [Array.getElem_setIfInBounds hj]; simp [hij]⟩
      · simpa using Array.mem_setIfInBounds hlt
    · exact ⟨fun q h => h, acc[i], Array.getElem_mem hlt, hp.1⟩

/-- Keeping the best locally originated route of each prefix keeps a route of each prefix. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from h _ _ (Or.inl hx)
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
    obtain ⟨h1, h2⟩ := localBest_step p acc a
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr h2
      · exact Or.inl h
    · exact Or.inr (h1 _ h)

end FatTree.Irregular.K20.Sol
