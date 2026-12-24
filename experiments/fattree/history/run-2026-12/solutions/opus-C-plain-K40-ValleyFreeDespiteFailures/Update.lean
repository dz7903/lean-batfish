import LeanBatfishLib

/-!
# Facts about one router's update that the CB-graph's edges use
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths (`exports_mem`, without the main RIB). -/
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

/-- The main RIB keeps a routing route of distance and metric 0. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem mem_set!_self {acc : Array Route} {i : Nat} (h : i < acc.size) (r : Route) : r ∈ acc.set! i r := by
  exact Array.mem_iff_getElem.mpr ⟨i, by simp [h], by simp⟩

theorem mem_set!_other {acc : Array Route} {i j : Nat} (hj : j < acc.size) (hij : j ≠ i) (r : Route) :
    acc[j] ∈ acc.set! i r := by
  rw [Array.set!_eq_setIfInBounds]
  exact Array.mem_iff_getElem.mpr ⟨j, by simp [hj], Array.getElem_setIfInBounds_ne _ (Ne.symm hij)⟩

/-- The networks of the routes kept by `localBest`. -/
theorem localBest_net (p : BgpProcess) (rs : Array Route) :
    ∀ x ∈ rs, ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  -- Invariant: every network of the routes seen has a route in the accumulator.
  suffices h : ∀ (l : List Route) (acc : Array Route),
      ∀ x, (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
          let mech := (r.bgp.map (fun (a : BgpAttrs) => a.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == r.network &&
              (o.bgp.map (fun (a : BgpAttrs) => a.originMechanism)).getD .learned == mech with
          | none => acc.push r
          | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network by
    intro x hx
    exact h _ #[] x (Or.inl (Array.mem_toList_iff.mpr hx))
  intro l
  induction l with
  | nil =>
    intro acc x hx
    rcases hx with hx | hx
    · cases hx
    · simpa using hx
  | cons r l ih =>
    intro acc x hx
    simp only [List.foldl_cons]
    apply ih
    -- After one step, `x`'s network (if seen) and `r`'s are kept.
    have key : ∀ q, (q = r.network ∨ ∃ y ∈ acc, y.network = q) →
        ∃ y ∈ (match acc.findIdx? fun o => o.network == r.network &&
              (o.bgp.map (fun (a : BgpAttrs) => a.originMechanism)).getD .learned ==
                (r.bgp.map (fun (a : BgpAttrs) => a.originMechanism)).getD .learned with
          | none => acc.push r
          | some i => if localBest.less p ((r.bgp.map (fun (a : BgpAttrs) => a.originMechanism)).getD .learned) r acc[i]!
              then acc.set! i r else acc), y.network = q := by
      intro q hq
      split
      · rcases hq with rfl | ⟨y, hy, rfl⟩
        · exact ⟨r, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
      · rename_i i hi
        have hil := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, -⟩ := hil
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        split
        · rcases hq with rfl | ⟨y, hy, rfl⟩
          · exact ⟨r, mem_set!_self hlt r, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
            by_cases hij : j = i
            · subst hij
              exact ⟨r, mem_set!_self hlt r, hpi.1.symm⟩
            · exact ⟨acc[j], mem_set!_other hj hij r, rfl⟩
        · rcases hq with rfl | ⟨y, hy, rfl⟩
          · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
          · exact ⟨y, hy, rfl⟩
    rcases hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (key _ (Or.inl rfl))
      · exact Or.inl hx
    · exact Or.inr (key _ (Or.inr hx))

end FatTree.Plain.K40.Sol
