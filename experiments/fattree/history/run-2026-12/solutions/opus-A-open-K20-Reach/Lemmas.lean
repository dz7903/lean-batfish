import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Wan

/-! Generic lemmas about one router's update. -/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

theorem mem_mainRib_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem redistribute_proto {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    bgpProtoB y = true := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i o ho
      simp only [pure, Except.pure, Except.ok.injEq] at h
      split at h
      · cases h
        simp only [bgpProtoB]; rw [process_protocol ho]
        simp [Bgp.fromMainRib]
      · cases h

theorem importRoute_proto {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : bgpProtoB y = true := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hn : x.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
      | some nh =>
        simp only [hn] at h
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          subst h
          simp only [bgpProtoB]
          split <;> simp
        · simp only [bind, Except.bind] at h
          split at h
          · cases h
          · rename_i o ho
            simp only [pure, Except.pure, Except.ok.injEq] at h
            split at h
            · cases h
              simp only [bgpProtoB]
              rw [process_protocol ho]
              split <;> simp
            · cases h

/-- One step of `localBest` keeps a route of every network and adds one of the new route's. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let acc' := (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)
    (∀ y ∈ acc, ∃ y' ∈ acc', y'.network = y.network) ∧ ∃ y' ∈ acc', y'.network = r.network := by
  intro acc'
  simp only [acc']
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = r.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    split
    · simp only [Array.set!_eq_setIfInBounds]
      refine ⟨fun y hy => ?_, ⟨r, Array.mem_setIfInBounds hlt, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
      by_cases hij : i = j
      · subst hij; exact ⟨r, Array.mem_setIfInBounds hlt, hnet.symm⟩
      · refine ⟨_, Array.getElem_mem (by simpa using hj), ?_⟩
        rw [Array.getElem_setIfInBounds_ne hj hij]
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hnet⟩⟩

theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route),
      (∀ y ∈ acc, ∃ y' ∈ l.foldl (fun acc r => (let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)) acc,
          y'.network = y.network) ∧
      (∀ x ∈ l, ∃ y' ∈ l.foldl (fun acc r => (let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)) acc,
          y'.network = x.network) from (this l #[]).2 x hx
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun y hy => ⟨y, hy, rfl⟩, fun x hx => by cases hx⟩
  | cons a as ih =>
    intro acc
    obtain ⟨h1, h2⟩ := localBest_step p acc a
    obtain ⟨ih1, ih2⟩ := ih _
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨y', hy', he⟩ := h1 y hy
      obtain ⟨y'', hy'', he'⟩ := ih1 y' hy'
      exact ⟨y'', hy'', he'.trans he⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y', hy', he⟩ := h2
        obtain ⟨y'', hy'', he'⟩ := ih1 y' hy'
        exact ⟨y'', hy'', he'.trans he⟩
      · exact ih2 x hx

/-- `exports_mem` for sessions that advertise inactive routes. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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

theorem cand_proto {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) {y : Route} (hy : y ∈ cands) :
    bgpProtoB y = true := by
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hr⟩ | ⟨a, ha, _⟩ |
    ⟨l, _, k, _, xs, _, x, _, hi⟩ | ⟨a, _, e, _, hi⟩ | ⟨ys, hys, hy⟩
  · exact redistribute_proto hr
  · simp [hann] at ha
  · exact importRoute_proto hi
  · exact importRoute_proto hi
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    simp [hagg] at ha

theorem origin_cand {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {c y : Route}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) (hc : c ∈ old.main)
    (hy : Bgp.redistribute r.config p pol mech c = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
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
  have hyo : y ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := c) (zs := #[y]) (Array.mem_toList_iff.mpr hc)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y', hy', hn⟩ := localBest_net (p := p) hyo
  obtain ⟨z, hz, hk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := y')
    (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  refine ⟨z, hz, ?_⟩
  have := congrArg (·.1) hk
  simp only [sourceKey] at this
  rw [this, hn]

end FatTree.Open.K20.Trial
