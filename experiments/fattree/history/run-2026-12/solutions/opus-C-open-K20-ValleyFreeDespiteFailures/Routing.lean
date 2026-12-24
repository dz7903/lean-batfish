import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph

* the main RIB keeps a routing route of preference `(0, 0)` (a connected route);
* the local best of the originated routes keeps a route for every network it is given one for;
* a router sends, over a session that advertises inactive routes, the export of each of its
  best paths.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model

/-- The main RIB keeps a routing route of preference `(0, 0)`. -/
theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (hk : Rib.mainPreference s = (0, 0)) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  rw [hk]
  simp [Rib.morePreferred]

/-- The networks of the routes of `l`. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let acc' := (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)
    (∀ y ∈ acc, ∃ y' ∈ acc', y'.network = y.network) ∧ ∃ y' ∈ acc', y'.network = r.network := by
  intro acc'
  simp only [acc']
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨r, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
    split
    · -- `acc[i]` is replaced by `r`, of the same network.
      have hmem : ∀ j (hj : j < acc.size), ∃ y' ∈ acc.set! i r, y'.network = acc[j].network := by
        intro j hj
        have hsz : (acc.set! i r).size = acc.size := by simp [Array.set!_eq_setIfInBounds]
        refine ⟨(acc.set! i r)[j]'(hsz ▸ hj), Array.getElem_mem _, ?_⟩
        simp only [Array.set!_eq_setIfInBounds]
        by_cases hij : i = j
        · subst hij; simp only [Array.getElem_setIfInBounds_self]; exact hpi.1.symm
        · rw [Array.getElem_setIfInBounds_ne _ hij]
      refine ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        exact hmem j hj
      · obtain ⟨y', hy', he⟩ := hmem i hlt
        exact ⟨y', hy', he.trans hpi.1⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

theorem localBest_net (p : BgpProcess) {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hz := Array.mem_toList_iff.mpr hz
  generalize rs.toList = l at hz
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (∀ y ∈ acc, ∃ y' ∈ l.foldl (fun acc r => (let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)) acc,
          y'.network = y.network) ∧
      (∀ z ∈ l, ∃ y' ∈ l.foldl (fun acc r => (let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)) acc,
          y'.network = z.network) from (h l #[]).2 z hz
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun y hy => ⟨y, hy, rfl⟩, fun z hz => by cases hz⟩
  | cons a as ih =>
    intro acc
    obtain ⟨hk, hr⟩ := localBest_step p acc a
    obtain ⟨ihk, ihz⟩ := ih (let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc)
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · obtain ⟨y1, hy1, he1⟩ := hk y hy
      obtain ⟨y2, hy2, he2⟩ := ihk y1 hy1
      exact ⟨y2, hy2, he2.trans he1⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · obtain ⟨y1, hy1, he1⟩ := hr
        obtain ⟨y2, hy2, he2⟩ := ihk y1 hy1
        exact ⟨y2, hy2, he2.trans he1⟩
      · exact ihz z hz

/-- A router sends, over a session that advertises inactive routes and has no add-path, the
export of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hai : s.advertiseInactive = true) {r : Route}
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
    · simp [hai, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Open.K20.Sol
