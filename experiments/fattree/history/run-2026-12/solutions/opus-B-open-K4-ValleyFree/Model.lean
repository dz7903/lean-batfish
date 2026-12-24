import LeanBatfishLib

/-!
# Facts about one router's update, used by the CB-graph

* `exports_mem_self`: a router that exports from its BGP RIB sends the export of each best
  path it originated itself;
* `localBest_network`, `bgpCandidates_originated`: a route the router originates from its
  main RIB gives a candidate for the same network;
* `redistribute_protocol`, `importRoute_protocol`: redistributed and imported routes are BGP
  routes.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- A router whose configuration exports from the BGP RIB sends, over a session without
add-path, the export of each best path it originated. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hcfg : k.config.exportBgpFromBgpRib = true)
    {r : Route} (hr : r ∈ ks.bgpBest)
    (hself : (r.bgp.map (·.receivedFrom)) = some .self) {e : Route}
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
    · simp [hcfg, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem foldl_keeps_network (f : Array Route → Route → Array Route)
    (h1 : ∀ acc a, ∃ y ∈ f acc a, y.network = a.network)
    (h2 : ∀ acc a, ∀ z ∈ acc, ∃ y ∈ f acc a, y.network = z.network) :
    ∀ (l : List Route) (acc : Array Route) (x : Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc x h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (h1 acc x)
      · exact Or.inl h
    · obtain ⟨y', hy', hy'n⟩ := h2 acc a y hy
      exact Or.inr ⟨y', hy', hy'n.trans hyx⟩

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keeps_network _ ?_ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  · intro acc a
    simp only []
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      have hpi := Array.findIdx?_eq_some_iff_getElem.mp hi
      obtain ⟨hlt, hpred, _⟩ := hpi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      split
      · exact ⟨a, by simp only [Array.set!, Array.setIfInBounds, hlt, dite_true]; exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hpred.1⟩
  · intro acc a z hz
    simp only []
    split
    · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
    · rename_i i hi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        have hpi := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpred, _⟩ := hpi
        by_cases hij : i = j
        · subst hij
          refine ⟨a, ?_, ?_⟩
          · simp only [Array.set!, Array.setIfInBounds, hlt, dite_true]; exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at hpred
            exact hpred.1.symm
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!, Array.setIfInBounds, hlt, dite_true]
          rw [Array.mem_iff_getElem]
          refine ⟨j, by simpa using hj, ?_⟩
          rw [Array.getElem_set_ne]
          exact hij
      · exact ⟨z, hz, rfl⟩


/-- A route the router redistributes from its main RIB gives a candidate of the same network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {x b : Route}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) (hx : x ∈ old.main)
    (hb : Bgp.redistribute r.config p pol mech x = .ok (some b)) :
    ∃ y ∈ cands, y.network = b.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hborig : b ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[b]) ?_ (by simp)
    simp [hb, bind, Except.bind, pure, Except.pure]
  obtain ⟨y, hy, hyn⟩ := localBest_network p hborig
  obtain ⟨y', hy', hsk⟩ := evictSameSource_source (rs := localBest p originated ++
      (announced ++ received ++ external).filter (fun x => match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs) (x := y)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg (·.1) hsk
  simp only [sourceKey] at this
  rw [this, hyn]

/-- Redistributed routes are BGP routes. -/
theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [Policy.process_protocol ho]; rfl
    · cases h

/-- Imported routes are BGP routes. -/
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals
    first
    | (subst h; simp; done)
    | (rename_i ho hacc; subst h; rw [Policy.process_protocol ho]; split <;> simp)

end FatTree.Open.K4.Sol
