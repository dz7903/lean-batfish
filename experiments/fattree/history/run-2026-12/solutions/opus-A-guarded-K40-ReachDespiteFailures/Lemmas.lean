import LeanBatfishLib

/-!
# Lemmas about one router's update, for the liveness proof
-/

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Model Reasoning

/-- The condition under which a router exports one of its best paths (`Router.exportPairs`),
without the parts that depend on the session. -/
def keepB (k : Router) (ks : RouterState) (r : Route) : Bool :=
  (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes ks.main).isActive r

/-- A router sends, over a session without add-path, the export of each best path it keeps. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : keepB k ks r = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hk' : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true := by
    unfold keepB at hkeep
    simp only [Bool.or_eq_true] at hkeep ⊢
    rcases hkeep with h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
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
    · simp only [hk', if_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## The main RIB -/

/-- A routing route with the least preference key `(0, 0)` is in the main RIB. -/
theorem mem_mainRib_of_zero {L : Array Route} {c : Route} (hc : c ∈ L)
    (hnr : c.nonRouting = false) (hk : Rib.mainPreference c = (0, 0)) : c ∈ mainRib L := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  rw [hk]
  simp [Rib.morePreferred]

theorem morePreferred_trans {a b c : Nat × Nat} (h1 : Rib.morePreferred b a = false)
    (h2 : Rib.morePreferred c b = false) : Rib.morePreferred c a = false := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  simp only [Rib.morePreferred, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_imp,
    beq_iff_eq] at *
  omega

/-- A routing route offered to the main RIB is in it when no route the main RIB keeps for its
prefix is strictly preferred to it. -/
theorem mem_mainRib_of_kept {L : Array Route} {r : Route} (hr : r ∈ L) (hnr : r.nonRouting = false)
    (hkept : ∀ y ∈ mainRib L, y.network = r.network →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference r) = false) :
    r ∈ mainRib L := by
  have hrf : r ∈ L.filter (!·.nonRouting) := Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩
  obtain ⟨y, hy, hyn, _⟩ := bestBy_least (key := Rib.mainPreference) hrf
  have hyr := hkept y hy hyn
  have hymin : ∀ y' ∈ L.filter (!·.nonRouting), y'.network ≠ y.network ∨
      Rib.morePreferred (Rib.mainPreference y') (Rib.mainPreference y) = false := by
    have := (Array.mem_filter.mp (mem_dedup hy)).2
    simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
    exact this
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨hrf, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y' hy'
  by_cases hn : y'.network = r.network
  · right
    rcases hymin y' hy' with h | h
    · exact absurd (hn.trans hyn.symm) h
    · exact morePreferred_trans hyr h
  · exact Or.inl hn

/-! ## Locally originated routes -/

/-- A fold that keeps a route of every network it has seen. -/
theorem foldl_network (f : Array Route → Route → Array Route)
    (hstep : ∀ acc a, (∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) ∧
      ∃ y' ∈ f acc a, y'.network = a.network) :
    ∀ (l : List Route) (acc : Array Route) (r : Route), (r ∈ l ∨ ∃ y ∈ acc, y.network = r.network) →
      ∃ y ∈ l.foldl f acc, y.network = r.network := by
  intro l
  induction l with
  | nil => intro acc r h; simpa using h
  | cons a as ih =>
    intro acc r h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyr⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right; exact (hstep acc r).2
      · exact Or.inl h
    · right
      obtain ⟨y', hy', hy'n⟩ := (hstep acc a).1 y hy
      exact ⟨y', hy', hy'n.trans hyr⟩

theorem localBest_network {p : BgpProcess} {rs : Array Route} {r : Route} (hr : r ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = r.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_network _ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hr))
  intro acc a
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨a, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    split
    · refine ⟨fun y hy => ?_, ⟨a, Array.mem_setIfInBounds hlt, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
      by_cases hij : i = j
      · subst hij; exact ⟨a, Array.mem_setIfInBounds hlt, hnet.symm⟩
      · refine ⟨acc[j], ?_, rfl⟩
        have hj' : j < (acc.setIfInBounds i a).size := by simpa using hj
        have := Array.getElem_mem hj'
        rw [Array.getElem_setIfInBounds_ne hj hij] at this
        exact this
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hnet⟩⟩


/-- The candidates of the BGP RIB include, for each route the router redistributes from its
main RIB, a route of the same network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hyo : y ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y'', hy'', hn''⟩ := localBest_network (p := p) hyo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy''))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hn'']


/-! ## Protocols of the candidates -/

/-- A BGP-learned or BGP-originated protocol. -/
def bgpProto (r : Route) : Bool := r.protocol == .bgp || r.protocol == .ibgp

theorem importRoute_proto {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : bgpProto y = true := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; unfold bgpProto; split <;> simp; done))
  all_goals (try (subst h; simp [bgpProto]; done))
  all_goals
    rename_i o ho _
    subst h
    rw [bgpProto, Policy.process_protocol ho]
    split <;> simp

theorem redistribute_proto {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    bgpProto y = true := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [bgpProto, Policy.process_protocol ho]; simp [Bgp.fromMainRib]
    · cases h

/-- Without announcements, aggregates and input, every candidate has a BGP protocol. -/
theorem bgpCandidates_proto {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∀ y ∈ cands, bgpProto y = true := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨_, _, _, _, hr⟩ | ⟨a, ha, _⟩ | ⟨_, _, _, _, _, _, _, _, hi⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · exact redistribute_proto hr
  · rw [hann] at ha; simp at ha
  · exact importRoute_proto hi
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

end FatTree.Guarded.K40.Trial
