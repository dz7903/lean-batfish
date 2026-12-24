import LeanBatfishLib

/-!
# Facts about one router's update used by the proof

* `exports_mem_adv`: over a session that advertises inactive routes, a router sends the export of
  each of its best paths (`exports_mem` asks the path to be active in the main RIB);
* `localBest_network`: the locally originated routes a BGP RIB keeps cover every prefix
  originated;
* `bgpCandidates_originated`: a route the router originates from its main RIB gives a candidate
  for its prefix.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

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

/-- Replacing an element by one of the same network keeps the networks of an array. -/
theorem networks_set {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hr : acc[i].network = r.network) {y : Route} (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, hr.symm⟩
    simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
    exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
  · refine ⟨acc[j], ?_, rfl⟩
    simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
    exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [Array.getElem_set, hij]⟩

/-- A fold whose steps keep the networks of the accumulator and add the network of the route
they take covers the networks of all the routes. -/
theorem foldl_cover (F : Array Route → Route → Array Route)
    (hkeep : ∀ acc r, ∀ y ∈ acc, ∃ y' ∈ F acc r, y'.network = y.network)
    (hadd : ∀ acc r, ∃ y ∈ F acc r, y.network = r.network) :
    ∀ (l : List Route) (init : Array Route) (x : Route), x ∈ l →
      ∃ y ∈ l.foldl F init, y.network = x.network := by
  have grow : ∀ (l : List Route) (acc : Array Route), ∀ y ∈ acc,
      ∃ y' ∈ l.foldl F acc, y'.network = y.network := by
    intro l
    induction l with
    | nil => intro acc y hy; exact ⟨y, hy, rfl⟩
    | cons b bs ih =>
      intro acc y hy
      obtain ⟨y', hy', hn⟩ := hkeep acc b y hy
      obtain ⟨y'', hy'', hn'⟩ := ih _ y' hy'
      exact ⟨y'', hy'', hn'.trans hn⟩
  intro l
  induction l with
  | nil => intro _ _ hx; cases hx
  | cons a as ih =>
    intro init x hx
    rcases List.mem_cons.mp hx with h | hx
    · subst h
      obtain ⟨y, hy, hn⟩ := hadd init x
      obtain ⟨y', hy', hn'⟩ := grow as _ y hy
      exact ⟨y', hy', hn'.trans hn⟩
    · exact ih _ x hx

/-- The locally originated routes a BGP RIB keeps cover every prefix originated. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_cover _ ?_ ?_ _ _ x (Array.mem_toList_iff.mpr hx)
  · intro acc r y hy
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · exact networks_set hlt (beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hpi).1) hy
      · exact ⟨y, hy, rfl⟩
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hn : acc[i].network = r.network := beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hpi).1
      split
      · exact (networks_set hlt hn (Array.getElem_mem hlt)).imp fun _ h => ⟨h.1, h.2.trans hn⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hn⟩

/-- A route the router originates from its main RIB gives a candidate for its prefix. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hl : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨ws, hws⟩ := collect_each horig hl
  have hws' := hws
  simp only [hpol] at hws'
  have hzw : z ∈ ws := collect_mem hws' (Array.mem_toList_iff.mpr hx) (zs := #[z])
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hl hws hzw
  obtain ⟨y, hy, hn⟩ := localBest_network p hzo
  obtain ⟨c, hc, hk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := y)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hn]

end FatTree.Irregular.K4.Trial
