import LeanBatfishLib

/-! Facts about one router's update used by the liveness proof. -/

namespace FatTree.Guarded.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy

/-- A router sends the export of each best path it keeps for export (as `exports_mem`, with the
condition of `Router.exportPairs` in full). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : ((k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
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
    · have hk : (s.advertiseInactive ||
          (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        revert hkeep; cases s.advertiseInactive <;>
          cases (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) <;>
          cases Bgp.isReflectable r p.clientToClientReflection s <;> simp
      simp only [hk, if_true, he, bind, Except.bind, pure, Except.pure]
      rfl
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A routing route offered to the main RIB enters it when every route of the main RIB for its
prefix has its preference. -/
theorem mem_mainRib_of_key {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hkey : ∀ y ∈ mainRib rs, y.network = s.network →
      Rib.mainPreference y = Rib.mainPreference s) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  by_cases hyn : y.network = s.network
  · right
    obtain ⟨y', hy', hn', hle⟩ := bestBy_least (key := Rib.mainPreference) hy
    rw [← hkey y' hy' (hn'.trans hyn)]
    exact hle
  · exact Or.inl hyn

/-- Routes of a main RIB are routing routes. -/
theorem nonRouting_of_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

/-! ## Locally originated routes -/

theorem localBest_step_self (p : BgpProcess) (acc : Array Route) (r : Route) :
    ∃ y ∈ (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc),
      y.network = r.network := by
  simp only []
  split
  · exact ⟨r, Array.mem_push_self, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    split
    · refine ⟨r, ?_, rfl⟩
      rw [Array.mem_iff_getElem]
      refine ⟨i, by simp [Array.set!, hlt], ?_⟩
      simp [Array.set!, Array.getElem_setIfInBounds]
    · refine ⟨acc[i], Array.getElem_mem _, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      exact hpi.1

theorem localBest_step_keep (p : BgpProcess) (acc : Array Route) (r : Route) {x : Route}
    (hx : x ∈ acc) :
    ∃ y ∈ (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc),
      y.network = x.network := by
  simp only []
  split
  · exact ⟨x, Array.mem_push_of_mem _ hx, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    split
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      by_cases hij : i = j
      · subst hij
        refine ⟨r, ?_, ?_⟩
        · rw [Array.mem_iff_getElem]
          refine ⟨i, by simp [Array.set!, hlt], ?_⟩
          simp [Array.set!, Array.getElem_setIfInBounds]
        · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          exact hpi.1.symm
      · refine ⟨acc[j], ?_, rfl⟩
        rw [Array.mem_iff_getElem]
        refine ⟨j, by simp [Array.set!, hj], ?_⟩
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.getElem_setIfInBounds hj, if_neg hij]
    · exact ⟨x, hx, rfl⟩

theorem localBest_net (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this l #[] (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (localBest_step_self p acc x)
      · exact Or.inl h
    · right
      obtain ⟨y', hy', hyy⟩ := localBest_step_keep p acc a hy
      exact ⟨y', hy', hyy.trans hyx⟩

/-- **Origination**: the candidates include, for each route the router redistributes from its
old main RIB, a route for the same network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
    else [(p.redistributionPolicy, .redistribute)]))
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {o : Route}
    (ho : Bgp.redistribute r.config p pol mech x = .ok (some o)) :
    ∃ y ∈ cands, y.network = o.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hoi : o ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hm
    refine collect_mem horig hm hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[o]) (Array.mem_toList_iff.mpr hx)
      (by simp [ho, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_net p hoi
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) :
      y ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨y', hy', ?_⟩
  have : y'.network = y.network := congrArg (·.1) hk
  rw [this, hyn]


/-! ## Protocols of BGP candidates -/

/-- A BGP route: what the BGP RIB holds. -/
abbrev IsBgpProto (r : Route) : Prop := r.protocol = .bgp ∨ r.protocol = .ibgp

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    IsBgpProto y := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; left; rw [process_protocol ho]; rfl
    · cases h

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : IsBgpProto y := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; simp_all [IsBgpProto]; done))
  all_goals
    subst h
    have hp := process_protocol ‹process _ _ _ = Except.ok _›
    unfold IsBgpProto; rw [hp]; dsimp only; split <;> simp

/-- With no announcements, no aggregates and no input, every BGP candidate is a BGP route. -/
theorem bgpCandidates_protocol {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∀ y ∈ cands, IsBgpProto y := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hr⟩ | ⟨a, ha, _⟩ | ⟨l, _, k, _, xs, _, x, _, hi⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · exact redistribute_protocol hr
  · rw [hann] at ha; simp at ha
  · exact importRoute_protocol hi
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

end FatTree.Guarded.K4.Sol
