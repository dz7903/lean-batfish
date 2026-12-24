import experiments.fattree.runs.trial.Input

/-!
# Facts about one router's update used by the CB-graph
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Reasoning

/-- `localBest` keeps a route for every network it is offered one for. -/
theorem localBest_net (p : BgpProcess) (rs : Array Route) {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx' := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx'
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (∀ x ∈ l, ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
          y.network = x.network) ∧
      (∀ z ∈ acc, ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
          y.network = z.network) from (h l #[]).1 x hx'
  intro l
  induction l with
  | nil => intro acc; exact ⟨by simp, fun z hz => ⟨z, hz, rfl⟩⟩
  | cons a as ih =>
    intro acc
    -- One step keeps a route of each network, and adds one for `a`.
    have step : ∀ acc : Array Route,
        (∃ y ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push a
          | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
            y.network = a.network) ∧
        (∀ z ∈ acc, ∃ y ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push a
          | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
            y.network = z.network) := by
      intro acc
      simp only []
      split
      · exact ⟨⟨a, Array.mem_push_self, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
      · rename_i i hi
        obtain ⟨hlt, hcond⟩ : ∃ h : i < acc.size, (acc[i].network == a.network &&
            (acc[i].bgp.map (·.originMechanism)).getD .learned ==
              (a.bgp.map (·.originMechanism)).getD .learned) = true := by
          have := Array.findIdx?_eq_some_iff_getElem.mp hi
          exact ⟨this.1, this.2.1⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · refine ⟨⟨a, ?_, rfl⟩, fun z hz => ?_⟩
          · simp only [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
            by_cases hij : i = j
            · subst hij
              refine ⟨a, ?_, hcond.1.symm⟩
              simp only [Array.set!_eq_setIfInBounds]
              exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
            · refine ⟨acc[j], ?_, rfl⟩
              simp only [Array.set!_eq_setIfInBounds]
              exact Array.mem_iff_getElem.mpr ⟨j, by simp [hj], by rw [Array.getElem_setIfInBounds_ne (h := hij)]⟩
        · exact ⟨⟨acc[i], Array.getElem_mem hlt, hcond.1⟩, fun z hz => ⟨z, hz, rfl⟩⟩
    obtain ⟨h1, h2⟩ := step acc
    obtain ⟨ih1, ih2⟩ := ih (let mech := (a.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push a
          | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc)
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y, hy, hyn⟩ := h1
        obtain ⟨y', hy', hy'n⟩ := ih2 y hy
        exact ⟨y', by simpa using hy', hy'n.trans hyn⟩
      · obtain ⟨y', hy', hy'n⟩ := ih1 x hx
        exact ⟨y', by simpa using hy', hy'n⟩
    · obtain ⟨y, hy, hyn⟩ := h2 z hz
      obtain ⟨y', hy', hy'n⟩ := ih2 y hy
      exact ⟨y', by simpa using hy', hy'n.trans hyn⟩

/-- A router sends, over a session without add-path, the export of each best path it keeps for
export: active in its main RIB, or its own when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hrib : k.config.exportBgpFromBgpRib = true) {r : Route}
    (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      r.bgp.map (·.receivedFrom) = some .self) {e : Route}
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
    · rcases hkeep with hact | hself
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hself, hrib, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem step_filter {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {n : Prefix} (hc : wanRejectsB r n = true) {D : Array String}
    (hok : PoliciesOk r.config D) (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    r.step net X input = r.step net X (input.filter fun a => a.2.network != n) := by
  simp only [Router.step]
  rw [bgpStep_filter hc hok hin]

theorem nonRouting_of_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

end FatTree.Open.K4.Sol
