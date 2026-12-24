import LeanBatfishLib

/-!
# Generic lemmas for the proof of `FatTree.Irregular.K12.reach`
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- Choosing among locally originated routes keeps a route of each network. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ y' ∈ localBest p rs, y'.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hy := Array.mem_toList_iff.mpr hy
  generalize rs.toList = l at hy
  suffices ∀ (acc : Array Route), (y ∈ l ∨ ∃ o ∈ acc, o.network = y.network) →
      ∃ y' ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y'.network = y.network from this _ (Or.inl hy)
  clear hy
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- One step keeps a route of each network it had, and has one for `a`.
    have hstep : (∀ o ∈ acc, ∃ o' ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned ==
              (a.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned) a acc[i]!
              then acc.set! i a else acc), o'.network = o.network) ∧
        (∃ o' ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned ==
              (a.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map (fun x : BgpAttrs => x.originMechanism)).getD .learned) a acc[i]!
              then acc.set! i a else acc), o'.network = a.network) := by
      split
      · exact ⟨fun o ho => ⟨o, Array.mem_push_of_mem _ ho, rfl⟩, ⟨a, Array.mem_push_self, rfl⟩⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        have hnet : acc[i].network = a.network := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          exact hpi.1
        split
        · refine ⟨fun o ho => ?_, ⟨a, Array.mem_setIfInBounds hlt, rfl⟩⟩
          obtain ⟨m, hm, rfl⟩ := Array.mem_iff_getElem.mp ho
          by_cases hmi : m = i
          · subst hmi
            exact ⟨a, Array.mem_setIfInBounds hlt, hnet.symm⟩
          · refine ⟨acc[m], ?_, rfl⟩
            rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
            refine ⟨m, by simpa using hm, ?_⟩
            rw [Array.getElem_setIfInBounds_ne]
            exact fun h => hmi h.symm
        · exact ⟨fun o ho => ⟨o, ho, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hnet⟩⟩
    rcases h with h | ⟨o, ho, hon⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr hstep.2
      · exact Or.inl h
    · obtain ⟨o', ho', hon'⟩ := hstep.1 o ho
      exact Or.inr ⟨o', ho', hon'.trans hon⟩

/-- A route redistributed into BGP is a BGP route. -/
theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_protocol ho]; rfl
    · cases h

/-- A route imported over a session is a BGP route. -/
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; simp; done))
  all_goals (rename_i ho _; subst h; rw [process_protocol ho]; simp)

/-- The candidates of the BGP RIB are BGP routes, when the router makes no announcements and
no aggregates. -/
theorem bgpCandidates_protocol {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    {y : Route} (hy : y ∈ cands) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  rcases bgpCandidates_from h hy with ⟨_, _, _, _, hr⟩ | ⟨a, ha, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi⟩ | ⟨_, _, _, _, hi⟩ | ⟨ys, hys, hy⟩
  · exact Or.inl (redistribute_protocol hr)
  · rw [hann] at ha; simp at ha
  · exact importRoute_protocol hi
  · exact importRoute_protocol hi
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

/-- The candidates include a route of the network of each route the router originates with
`network` statements. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hexp : r.config.exportBgpFromBgpRib = true) {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simp [hexp]
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hyo : y ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hn1⟩ := localBest_network (p := p) hyo
  obtain ⟨y2, hy2, hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (x := y1)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, ?_⟩
  have : y2.network = y1.network := congrArg Prod.fst hk
  rw [this, hn1]

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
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

end LeanBatfish.Model
