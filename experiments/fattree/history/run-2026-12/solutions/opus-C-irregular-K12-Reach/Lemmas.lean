import LeanBatfishLib

/-!
# Facts about one router's update

Facts the CB-graph's verification conditions need, about any router:

* a router whose sessions advertise inactive routes sends the export of each of its best paths
  (`exports_mem_adv`);
* a route a router originates by redistribution gives a candidate of its BGP RIB for its network
  (`bgpCandidates_orig`);
* a routing route of administrative distance and metric 0 stays in the main RIB
  (`mem_mainRib_zero`).
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model

/-- A router sends, over a session that advertises inactive routes and has no add-path, the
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

/-- A fold that keeps a route of each network it has seen, and adds one of the network of each
route it takes. -/
theorem foldl_keeps_network {f : Array Route → Route → Array Route}
    (h1 : ∀ acc x n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ f acc x, y.network = n)
    (h2 : ∀ acc x, ∃ y ∈ f acc x, y.network = x.network) {n : Prefix} :
    ∀ (l : List Route) (acc : Array Route), ((∃ x ∈ l, x.network = n) ∨ ∃ y ∈ acc, y.network = n) →
      ∃ y ∈ l.foldl f acc, y.network = n := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with ⟨x, hx, hxn⟩ | h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (hxn ▸ h2 acc x)
      · exact Or.inl ⟨x, hx, hxn⟩
    · exact Or.inr (h1 acc a n h)

theorem mem_set!_network {acc : Array Route} {i : Nat} {r y : Route} (hi : i < acc.size)
    (hr : (acc[i]'hi).network = r.network) (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, hr.symm⟩
    simp only [Array.set!_eq_setIfInBounds]
    exact Array.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩
  · refine ⟨acc[j], ?_, rfl⟩
    simp only [Array.set!_eq_setIfInBounds]
    exact Array.mem_iff_getElem.mpr ⟨j, by simp only [Array.size_setIfInBounds]; exact hj, Array.getElem_setIfInBounds_ne hj hij⟩

/-- Locally originated routes keep a route of each network. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {r : Route} (hr : r ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = r.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keeps_network ?_ ?_ _ _ (Or.inl ⟨r, Array.mem_toList_iff.mpr hr, rfl⟩)
  · intro acc x n ⟨y, hy, hyn⟩
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · rename_i i hi
      have hlt := Array.findIdx?_eq_some_iff_getElem.mp hi
      obtain ⟨hlt, hpi, _⟩ := hlt
      split
      · obtain ⟨y', hy', hy'n⟩ := mem_set!_network hlt (by simp at hpi; exact hpi.1) hy
        exact ⟨y', hy', hy'n.trans hyn⟩
      · exact ⟨y, hy, hyn⟩
  · intro acc x
    dsimp only
    split
    · exact ⟨x, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hpi' : (acc[i]'hlt).network = x.network := by simp at hpi; exact hpi.1
      split
      · refine ⟨x, ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hpi'⟩

/-- **A route a router originates by redistribution** gives a candidate of its BGP RIB for its
network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y', hy', hy'n⟩ := localBest_network (p := p) hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy') : y' ∈ localBest p originated ++
      (announced ++ received ++ external).filter (fun x =>
        match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, hy'n]

/-- A routing route of distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (hadmin : s.admin = 0) (hmetric : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, hadmin, hmetric]

end FatTree.Irregular.K12.Sol
