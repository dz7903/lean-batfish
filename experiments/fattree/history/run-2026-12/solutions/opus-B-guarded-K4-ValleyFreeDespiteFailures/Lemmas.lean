import LeanBatfishLib

/-!
# Generic facts about one router's update, used by the CB-graph's verification conditions
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- A step of `localBest` keeps every network it had and adds the route's. -/
theorem localBest_step_networks (p : BgpProcess) (acc : Array Route) (r : Route) :
    let acc' := (fun acc r =>
      let mech := (Option.map (fun x => x.originMechanism) r.bgp).getD OriginMechanism.learned
      match Array.findIdx? (fun o => o.network == r.network &&
          (Option.map (fun x => x.originMechanism) o.bgp).getD OriginMechanism.learned == mech) acc with
      | none => acc.push r
      | some i => if Model.localBest.less p mech r acc[i]! = true then acc.set! i r else acc) acc r
    (∃ y ∈ acc', y.network = r.network) ∧ ∀ y ∈ acc, ∃ y' ∈ acc', y'.network = y.network := by
  intro acc'
  simp only [acc']
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · rw [Array.set!_eq_setIfInBounds]
      have hr : r ∈ acc.setIfInBounds i r :=
        Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], Array.getElem_setIfInBounds_self _⟩
      refine ⟨⟨r, hr, rfl⟩, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
      by_cases hij : i = j
      · subst hij; exact ⟨r, hr, hp.1.symm⟩
      · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simp [hj],
          Array.getElem_setIfInBounds_ne hj hij⟩, rfl⟩
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hp.1⟩, fun y hy => ⟨y, hy, rfl⟩⟩

/-- `localBest` keeps a route of every network it is offered. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl _ acc, y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    have hs := localBest_step_networks p acc a
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr hs.1
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := hs.2 y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩


/-- The candidates of the BGP RIB include a route of the network of every route the router
originates from its old main RIB. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hpol : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hfind : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hred : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hpol' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := by
    simpa [bgpOrigination] using hpol
  obtain ⟨zs, hzs⟩ := collect_each horig hpol'
  have hyo : y ∈ originated := by
    refine collect_mem horig hpol' hzs ?_
    simp only [hfind] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hn1⟩ := localBest_network (p := p) hyo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  exact ⟨y', hy', (congrArg Prod.fst hk).trans hn1⟩

/-- A router sends, over a session without add-path, the export of each best path that its
export keeps: one it originated, when it exports from its BGP RIB, or one active in its main
RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · rcases hkeep with hkeep | hkeep
      · simp only [Bool.and_eq_true] at hkeep
        simp [hkeep, he, bind, Except.bind, pure, Except.pure]
      · simp [hkeep, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Guarded.K4.Trial
