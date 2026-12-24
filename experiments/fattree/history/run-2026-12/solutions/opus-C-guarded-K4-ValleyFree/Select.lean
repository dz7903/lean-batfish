import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph's conditions

What a router sends of its best path (also a locally originated one, which is not active in its
main RIB), that locally originated candidates leave one per prefix, and the main RIB's routes of
distance 0.
-/

namespace FatTree.Guarded.K4.VF
open LeanBatfish LeanBatfish.Model

/-- A router sends, over a session without add-path, the export of each best path that is active
in its main RIB or that it originated itself (when it exports from its BGP RIB). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hk : (Rib.ofRoutes ks.main).isActive r = true ∨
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
    · rcases hk with hact | ⟨hexp, hrf⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, hrf, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Locally originated routes keep a route of each prefix they had. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  generalize hf : (fun (acc : Array Route) (r : Route) =>
      have mech := (Option.map (fun x => x.originMechanism) r.bgp).getD OriginMechanism.learned
      match Array.findIdx? (fun o => o.network == r.network &&
          (Option.map (fun x => x.originMechanism) o.bgp).getD OriginMechanism.learned == mech) acc with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! = true then acc.set! i r else acc) = f
  have hnew : ∀ acc r, ∃ y ∈ f acc r, y.network = r.network := by
    intro acc r
    subst hf
    simp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · refine ⟨r, ?_, rfl⟩
        rw [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp [Array.getElem_setIfInBounds]⟩
      · refine ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
  have hkeep : ∀ acc r n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ f acc r, y.network = n := by
    intro acc r n ⟨y, hy, hyn⟩
    subst hf
    simp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        rw [Array.set!_eq_setIfInBounds]
        by_cases hij : i = j
        · subst hij
          exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp [Array.getElem_setIfInBounds]⟩,
            hpi.1.symm.trans hyn⟩
        · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by rw [Array.size_setIfInBounds]; exact hj,
            by rw [Array.getElem_setIfInBounds hj]; simp [hij]⟩, hyn⟩
      · exact ⟨y, hy, hyn⟩
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network from
    this _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a l ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hnew acc x)
      · exact Or.inl h
    · exact Or.inr (hkeep acc a _ h)

/-- A routing route of distance and metric 0 is in the main RIB it is offered to. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (ha : c.admin = 0)
    (hm : c.metric = 0) (hnr : c.nonRouting = false) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The main RIB's routes are among those offered. -/
theorem mem_of_mainRib {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) : y ∈ rs := by
  have := (Array.mem_filter.mp (mem_dedup h)).1
  exact (Array.mem_filter.mp this).1

end FatTree.Guarded.K4.VF
