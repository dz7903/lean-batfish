import LeanBatfishLib

/-!
# Generic lemmas about one router's update, used by the CB-graph's conditions
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model Std.WP

/-- A triple with a weaker postcondition and a weaker condition on errors. -/
theorem triple_conv {α : Type} {x : EvalM α} {Q R : α → Prop} {E F : String → Prop}
    (ht : Triple x True Q E) (hQ : ∀ a, Q a → R a) (hE : ∀ e, E e → F e) :
    Triple x True R F := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQ a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hE m (Triple.iff.mp ht trivial)

/-- A route of a main RIB is one of the routes offered to it, and a routing one. -/
theorem mem_mainRib_sub {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y ∈ rs ∧ y.nonRouting = false := by
  have h1 := (Array.mem_filter.mp (mem_dedup h)).1
  have h2 := Array.mem_filter.mp h1
  exact ⟨h2.1, by simpa using h2.2⟩

/-- `exports_mem`, for a best path that the router keeps for export because it originated it
or because it is active. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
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
    · rcases hkeep with hact | ⟨hb, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hb, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The step of `localBest`. -/
abbrev lbStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (Option.map (fun x => x.originMechanism) r.bgp).getD OriginMechanism.learned
  match Array.findIdx? (fun o => o.network == r.network &&
      (Option.map (fun x => x.originMechanism) o.bgp).getD OriginMechanism.learned == mech) acc with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! = true then acc.set! i r else acc

theorem lbStep_cov (p : BgpProcess) (acc : Array Route) (r : Route) :
    (∃ y ∈ lbStep p acc r, y.network = r.network) ∧
    ∀ z : Route, (∃ y ∈ acc, y.network = z.network) →
      ∃ y ∈ lbStep p acc r, y.network = z.network := by
  simp only [lbStep]
  split
  · exact ⟨⟨r, by simp, rfl⟩, fun z ⟨y, hy, hn⟩ => ⟨y, Array.mem_push_of_mem _ hy, hn⟩⟩
  · rename_i i hi
    rw [Array.findIdx?_eq_some_iff_getElem] at hi
    obtain ⟨hlt, hpi, _⟩ := hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
    split
    · refine ⟨⟨r, ?_, rfl⟩, fun z ⟨y, hy, hn⟩ => ?_⟩
      · rw [Array.mem_iff_getElem]
        exact ⟨i, by simp [hlt], by simp [Array.set!]⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, by rw [← hn, ← hpi.1]⟩
          rw [Array.mem_iff_getElem]
          exact ⟨i, by simp [hlt], by simp [Array.set!]⟩
        · refine ⟨acc[j], ?_, hn⟩
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simp [hj], by simp only [Array.set!]; rw [Array.getElem_setIfInBounds (by simpa using hj)]; simp [hij]⟩
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hpi.1⟩, fun z h => h⟩

/-- `localBest` keeps a route for every network it is given one for. -/
theorem localBest_net (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (lbStep p) acc, y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (lbStep_cov p acc x).1
      · exact Or.inl h
    · exact Or.inr ((lbStep_cov p acc a).2 x h)


/-- **A route the router originates is a candidate**, up to its network: what its
redistribution policy makes of a route of its old main RIB gives a candidate for the same
network. -/
theorem cands_of_origin {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : String} {pol : RoutingPolicy} (hname : p.redistributionPolicy = some name)
    (hpol : r.config.routingPolicies.find? name = some pol) {x : Route} (hx : x ∈ old.main)
    {z : Route} (hz : Bgp.redistribute r.config p pol .redistribute x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hname, Option.bind_some, hpol] at hzs'
  have hz' : z ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    exact collect_mem hzs' (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_net p hz'
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hw))
  exact ⟨y, hy, (congrArg Prod.fst hyk).trans hwn⟩

end FatTree.Guarded.K12.Trial
