import LeanBatfishLib

/-!
# Facts about one router's update that the CB-graph's conditions use

* `localBest_network`: locally originated routes keep a route for each prefix originated;
* `mem_mainRib_zero`: a routing route of distance 0 and metric 0 is in the main RIB (nothing
  is preferred to it), so a connected subnet always is;
* `selectBgp_unique`: the BGP RIB selects one best path per prefix;
* `exports_mem_self`: a router sends the export of a best path it originated itself, when it
  exports from its BGP RIB (the variant of `exports_mem` for routes that are not active in
  the main RIB, such as the routes of `network` statements).
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The step of `localBest`. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (a : Route) :
    let f := fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∃ y ∈ f acc a, y.network = a.network) ∧ (∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) := by
  intro f
  simp only [f]
  split
  · exact ⟨⟨a, Array.mem_push_self, rfl⟩, fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · refine ⟨⟨a, ?_, rfl⟩, fun y hy => ?_⟩
      · simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_setIfInBounds hlt
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hij : i = j
        · subst hij
          refine ⟨a, ?_, hp.1.symm⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_setIfInBounds hlt
        · refine ⟨acc[j], ?_, rfl⟩
          have : (acc.setIfInBounds i a)[j]'(by simp [hj]) = acc[j] := by
            rw [Array.getElem_setIfInBounds hj]; simp [hij]
          simp only [Array.set!_eq_setIfInBounds]
          rw [← this]; exact Array.getElem_mem _
    · exact ⟨⟨acc[i], Array.getElem_mem _, hp.1⟩, fun y hy => ⟨y, hy, rfl⟩⟩

/-- **Local origination keeps every originated prefix.** -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hz := Array.mem_toList_iff.mpr hz
  suffices ∀ (l : List Route) (acc : Array Route), (z ∈ l ∨ ∃ y ∈ acc, y.network = z.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = z.network from this _ _ (Or.inl hz)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨h1, h2⟩ := localBest_step p acc a
    rcases h with h | ⟨y, hy, hyz⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr h1
      · exact Or.inl h
    · obtain ⟨y', hy', hyy⟩ := h2 y hy
      exact Or.inr ⟨y', hy', hyy.trans hyz⟩

/-- A routing route of distance 0 and metric 0 is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine Model.mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- **One best path per prefix.** -/
theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp : x.network = p := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  have hyq : y.network = q := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have hpq : p = q := hxp.symm.trans (hn.trans hyq)
  subst hpq
  rw [hp] at hq
  exact Option.some.inj hq

/-- A router that exports from its BGP RIB sends, over a session without add-path, the export
of each best path it originated. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hrib : k.config.exportBgpFromBgpRib = true) {r : Route}
    (hr : r ∈ ks.bgpBest) (hself : (r.bgp.map (·.receivedFrom)) = some .self) {e : Route}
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
    · simp [hrib, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Irregular.K12.Trial
