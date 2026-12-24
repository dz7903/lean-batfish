import LeanBatfishLib

/-!
# How routes move: what the library's lemmas leave to show

* `exports_mem_keep`: `exports_mem` for any best path the router keeps for export, also one it
  originated (`exportBgpFromBgpRib`), not only one active in its main RIB;
* `mem_mainRib_zero`: a main RIB keeps a routing route of distance and metric 0;
* `localBest_network`: the locally originated routes keep a route for every prefix;
* `bgpCandidates_orig`: a route redistributed from the old main RIB gives a candidate of the
  BGP RIB for its prefix.
-/

namespace LeanBatfish.Model

open Reasoning Policy

theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ ∃ a, r.bgp = some a ∧ a.receivedFrom = .self))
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
    · rcases hkeep with hact | ⟨hexp, a, ha, hrf⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, ha, hrf, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem localBest_network (p : BgpProcess) (rs : Array Route) {x : Route} (hx : x ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  -- Every prefix seen so far keeps a route in the accumulator.
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (∀ y ∈ l, ∃ w ∈ acc, w.network = y.network) ∨ True →
      ∀ y ∈ l, ∃ w ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        w.network = y.network by
    exact h _ #[] (Or.inr trivial) x hx
  -- One step keeps a route for every prefix the accumulator has one for, and adds one for the
  -- route it reads.
  have step : ∀ (acc : Array Route) (r : Route),
      let acc' := (let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)
      (∀ w ∈ acc, ∃ w' ∈ acc', w'.network = w.network) ∧ ∃ w' ∈ acc', w'.network = r.network := by
    intro acc r
    simp only []
    split
    · exact ⟨fun w hw => ⟨w, Array.mem_push_of_mem _ hw, rfl⟩, ⟨r, by simp, rfl⟩⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      have hget : acc[i]! = acc[i] := by simp [hlt]
      split
      · refine ⟨fun w hw => ?_, ⟨r, ?_, rfl⟩⟩
        · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
          by_cases hij : i = j
          · subst hij
            exact ⟨r, by simp [Array.mem_iff_getElem]; exact ⟨i, by simpa using hlt, by simp [Array.getElem_setIfInBounds]⟩, hpi.1.symm⟩
          · refine ⟨acc[j], ?_, rfl⟩
            simp only [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by
              rw [Array.getElem_setIfInBounds hj, if_neg hij]⟩
        · simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by
            rw [Array.getElem_setIfInBounds hlt, if_pos rfl]⟩
      · exact ⟨fun w hw => ⟨w, hw, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩
  intro l
  induction l with
  | nil => intro acc _ y hy; cases hy
  | cons r rs ih =>
    intro acc _ y hy
    simp only [List.foldl_cons]
    obtain ⟨hkeep, hnew⟩ := step acc r
    rcases List.mem_cons.mp hy with rfl | hy
    · -- the route read now: keep its witness through the rest
      have : ∀ (l : List Route) (acc : Array Route) (n : Prefix), (∃ w ∈ acc, w.network = n) →
          ∃ w ∈ l.foldl (fun acc r =>
            let mech := (r.bgp.map (·.originMechanism)).getD .learned
            match acc.findIdx? fun o => o.network == r.network &&
                (o.bgp.map (·.originMechanism)).getD .learned == mech with
            | none => acc.push r
            | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
            w.network = n := by
        intro l
        induction l with
        | nil => intro acc n h; exact h
        | cons r' rs' ih' =>
          intro acc n ⟨w, hw, hwn⟩
          simp only [List.foldl_cons]
          obtain ⟨w', hw', hwn'⟩ := (step acc r').1 w hw
          exact ih' _ n ⟨w', hw', hwn'.trans hwn⟩
      exact this rs _ _ hnew
    · exact ih _ (Or.inr trivial) y hy

/-- **A redistributed route is a candidate**: a route that the redistribution policy makes of a
route of the old main RIB gives a candidate for its prefix. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : String} (hname : p.redistributionPolicy = some name) {pol : RoutingPolicy}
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
  have hzo : z ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    refine collect_mem horig hmem hzs ?_
    simp only [hname, Option.bind_some, hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_network p originated hzo
  obtain ⟨y, hy, hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
      match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := w) (by simp [hw])
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hwn]

end LeanBatfish.Model
