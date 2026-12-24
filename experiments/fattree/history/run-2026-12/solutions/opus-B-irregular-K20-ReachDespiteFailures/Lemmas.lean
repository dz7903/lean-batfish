import LeanBatfishLib

/-!
# Lemmas about one router's update used by the CB-graph proof
-/

namespace FatTree.RFProof

open LeanBatfish LeanBatfish.Model Reasoning

/-- The two reasons, independent of the session, for which a router sends a best path. -/
def keepB (k : Router) (ks : RouterState) (r : Route) : Bool :=
  (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes ks.main).isActive r

/-- `exports_mem`, for best paths sent because they are active or originated locally. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : keepB k ks r = true) {e : Route}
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
    · simp only [keepB, Bool.or_eq_true] at hkeep
      rcases hkeep with h | h <;> simp [h, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- One step of `localBest` keeps a route of each network it had, and of the new route's. -/
theorem localBest_step_network (p : BgpProcess) (acc : Array Route) (r : Route) (n : Prefix)
    (h : (∃ y ∈ acc, y.network = n) ∨ r.network = n) :
    ∃ y ∈ (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc),
      y.network = n := by
  simp only []
  split
  · rcases h with ⟨y, hy, hyn⟩ | hr
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · exact ⟨r, Array.mem_push_self, hr⟩
  · rename_i i hi
    obtain ⟨hlt, hfound, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hfound
    have hai : acc[i]! = acc[i] := by simp [hlt]
    split
    · -- `acc[i]` is replaced by `r`, of the same network.
      have hr_mem : r ∈ acc.set! i r := by
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_setIfInBounds hlt
      rcases h with ⟨y, hy, hyn⟩ | hr
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hji : j = i
        · subst hji; exact ⟨r, hr_mem, hfound.1.symm.trans hyn⟩
        · refine ⟨acc[j], ?_, hyn⟩
          have : (acc.set! i r)[j]'(by simp [hj]) = acc[j] := by
            simp only [Array.set!_eq_setIfInBounds]
            exact Array.getElem_setIfInBounds_ne hj (Ne.symm hji)
          rw [← this]; exact Array.getElem_mem _
      · exact ⟨r, hr_mem, hr⟩
    · rcases h with ⟨y, hy, hyn⟩ | hr
      · exact ⟨y, hy, hyn⟩
      · exact ⟨acc[i], Array.getElem_mem _, hfound.1.trans hr⟩

/-- `localBest` keeps a route for each network it is given one for. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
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
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    by_cases hxs : x ∈ as
    · exact ih _ (Or.inl hxs)
    · apply ih _ (Or.inr _)
      apply localBest_step_network
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr rfl
        · exact absurd h hxs
      · exact Or.inl h

end FatTree.RFProof
