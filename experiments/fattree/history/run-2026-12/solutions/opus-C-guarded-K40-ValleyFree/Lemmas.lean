import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph

Generic facts, about any network: what a router exports, what its locally originated
candidates keep, what its main RIB holds.
-/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model Std.WP

/-- A triple with a weaker postcondition and a weaker condition on errors. -/
theorem triple_weaken' {α : Type} {x : EvalM α} {Q R : α → Prop} {E F : String → Prop}
    (ht : Triple x True Q E) (hQR : ∀ a, Q a → R a) (hEF : ∀ s, E s → F s) :
    Triple x True R F := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQR a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hEF m (Triple.iff.mp ht trivial)

/-- A router sends, over a session without add-path, the export of each best path that is
active in its main RIB, or that it originated when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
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
    · simp only [hkeep, ↓reduceIte, he, bind, Except.bind, pure, Except.pure, Option.map_some,
        Option.toArray_some]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem mem_setIfInBounds_self {acc : Array Route} {i : Nat} {a : Route} (hlt : i < acc.size) :
    a ∈ acc.setIfInBounds i a := by
  have h' : i < (acc.setIfInBounds i a).size := by simpa using hlt
  have := Array.getElem_mem h'
  rwa [Array.getElem_setIfInBounds_self] at this

/-- `localBest` keeps a route of every network it is offered. -/
theorem localBest_network (p : BgpProcess) (rs : Array Route) {r : Route} (hr : r ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = r.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have key : ∀ (l : List Route) (acc : Array Route),
      (∀ q ∈ l, ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = q.network) ∧
      (∀ y ∈ acc, ∃ y' ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y'.network = y.network) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨(fun q hq => by cases hq), fun y hy => ⟨y, hy, rfl⟩⟩
    | cons a as ih =>
      intro acc
      -- One step keeps a route of every network the accumulator had, and has one of `a`'s.
      have hstep : (∀ y ∈ acc, ∃ y' ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push a
          | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
          y'.network = y.network) ∧
          ∃ y' ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push a
          | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
          y'.network = a.network := by
        simp only []
        split
        · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨a, by simp, rfl⟩⟩
        · rename_i i hi
          obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          have hget : acc[i]! = acc[i] := by simp [hlt]
          split
          · refine ⟨fun y hy => ?_, ⟨a, ?_, rfl⟩⟩
            · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
              by_cases hji : j = i
              · subst hji
                refine ⟨a, ?_, hpi.1.symm⟩
                simp only [Array.set!_eq_setIfInBounds]
                exact mem_setIfInBounds_self hlt
              · refine ⟨acc[j], ?_, rfl⟩
                simp only [Array.set!_eq_setIfInBounds]
                have : (acc.setIfInBounds i a)[j]'(by simpa using hj) = acc[j] := by
                  rw [Array.getElem_setIfInBounds_ne hj (Ne.symm hji)]
                rw [← this]
                exact Array.getElem_mem _
            · simp only [Array.set!_eq_setIfInBounds]
              exact mem_setIfInBounds_self hlt
          · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩
      obtain ⟨hkeep, ha⟩ := hstep
      obtain ⟨ih1, ih2⟩ := ih _
      refine ⟨fun q hq => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · obtain ⟨y', hy', hn⟩ := ha
          obtain ⟨y'', hy'', hn'⟩ := ih2 y' hy'
          exact ⟨y'', hy'', hn'.trans hn⟩
        · exact ih1 q hq
      · obtain ⟨y', hy', hn⟩ := hkeep y hy
        obtain ⟨y'', hy'', hn'⟩ := ih2 y' hy'
        exact ⟨y'', hy'', hn'.trans hn⟩
  exact (key rs.toList #[]).1 r (Array.mem_toList_iff.mpr hr)

/-- A route of a main RIB is a routing route. -/
theorem nonRouting_of_mainRib {rs : Array Route} {x : Route} (h : x ∈ mainRib rs) :
    x.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

end FatTree.Guarded.K40.Sol
