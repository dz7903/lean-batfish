import LeanBatfishLib

/-!
# Generic lemmas about one router's update

* `exports_mem_inactive`: over a session that advertises inactive routes, a router sends the
  export of each of its best paths, active or not;
* `mem_mainRib_of_zero`: a routing route of distance and metric 0 is in the main RIB.
-/

namespace LeanBatfish.Model

open Reasoning

theorem exports_mem_inactive {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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

/-- A routing route of administrative distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

end LeanBatfish.Model

namespace LeanBatfish.Model

/-- Replacing an element keeps a route of each network of the array, when the new route has
the network of the one it replaces. -/
theorem setIfInBounds_network {acc : Array Route} {i : Nat} {r : Route}
    (hi : ∀ h : i < acc.size, acc[i].network = r.network) {w : Route} (hw : w ∈ acc) :
    ∃ w' ∈ acc.setIfInBounds i r, w'.network = w.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_setIfInBounds hj, (hi hj).symm⟩
  · refine ⟨(acc.setIfInBounds i r)[j]'(by simpa using hj), Array.getElem_mem _, ?_⟩
    rw [Array.getElem_setIfInBounds_ne hj hij]

/-- **Locally originated routes keep a route for each prefix.** -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  -- One step keeps a route of each network, and adds one of the route's.
  have step : ∀ (acc : Array Route) (r : Route),
      let f := fun (acc : Array Route) (r : Route) =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
      (∃ w ∈ f acc r, w.network = r.network) ∧
        (∀ w ∈ acc, ∃ w' ∈ f acc r, w'.network = w.network) := by
    intro acc r f
    simp only [f]
    split
    · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun w hw => ⟨w, Array.mem_push_of_mem _ hw, rfl⟩⟩
    · rename_i i hfi
      obtain ⟨hi, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have hnet : ∀ h : i < acc.size, acc[i].network = r.network := fun _ => hp.1
      split
      · rw [Array.set!_eq_setIfInBounds]
        exact ⟨⟨r, Array.mem_setIfInBounds hi, rfl⟩, fun w hw => setIfInBounds_network hnet hw⟩
      · exact ⟨⟨acc[i], Array.getElem_mem _, hp.1⟩, fun w hw => ⟨w, hw, rfl⟩⟩
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ w ∈ acc, w.network = x.network) →
      ∃ w ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        w.network = x.network from this _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨w, hw, hwn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right
        exact (step acc x).1
      · exact Or.inl h
    · right
      obtain ⟨w', hw', hw'n⟩ := (step acc a).2 w hw
      exact ⟨w', hw', hw'n.trans hwn⟩

end LeanBatfish.Model

namespace LeanBatfish.Model

open Reasoning

/-- **A route the router originates gives a candidate for its prefix.** -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {z : Route} (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hzo : z ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    exact collect_mem hzs' (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_network (p := p) hzo
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hw) :
      w ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hyk
  simp only [sourceKey] at this
  rw [this, hwn]

end LeanBatfish.Model
