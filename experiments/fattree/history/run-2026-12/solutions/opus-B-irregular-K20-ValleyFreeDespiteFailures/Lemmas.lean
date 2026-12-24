import LeanBatfishLib

/-!
# Facts about one router's update, for the CB-graph

General facts about `Router.step`, for any network: a route of the best key stays in the main
RIB; an origin keeps a route for each network it redistributes; when nothing is announced and
nothing aggregated, no BGP candidate is a connected route; and a router sends each best path
that it would keep for export.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- A routing route of distance and metric 0 is in the main RIB it is offered to. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A fold whose step keeps a route of each network it had and adds one of the element's
network keeps a route of each network it is given. -/
theorem foldl_network {f : Array Route → Route → Array Route}
    (hf : ∀ acc a, (∃ y ∈ f acc a, y.network = a.network) ∧
      ∀ z ∈ acc, ∃ y ∈ f acc a, y.network = z.network) {x : Route} :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).1
      · exact Or.inl h
    · obtain ⟨y, hy, hyn⟩ := h
      obtain ⟨y', hy', hyn'⟩ := (hf acc a).2 y hy
      exact Or.inr ⟨y', hy', hyn'.trans hyn⟩

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_network ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  dsimp only
  split
  · exact ⟨⟨a, Array.mem_push_self, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hmemi : a ∈ acc.setIfInBounds i a := by
      have h' : i < (acc.setIfInBounds i a).size := by simpa using hlt
      have := Array.getElem_mem h'
      simpa using this
    split
    · refine ⟨⟨a, by simpa using hmemi, rfl⟩, fun z hz => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hz
      by_cases hij : i = j
      · subst hij
        exact ⟨a, by simpa using hmemi, hpi.1.symm⟩
      · refine ⟨acc[j], ?_, rfl⟩
        have hj' : j < (acc.setIfInBounds i a).size := by simpa using hj
        have : (acc.setIfInBounds i a)[j] = acc[j] := by
          rw [Array.getElem_setIfInBounds_ne _ hij]
        simpa [this] using Array.getElem_mem hj'
    · exact ⟨⟨acc[i], Array.getElem_mem _, hpi.1⟩, fun z hz => ⟨z, hz, rfl⟩⟩

/-- A route redistributed into BGP has the protocol `bgp`. -/
theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_protocol ho]; rfl
    · cases h

/-- A route imported over a session has a BGP protocol. -/
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; simp; done))
  all_goals
    rename_i ho _
    subst h
    rw [process_protocol ho]
    split <;> simp

/-- With no announcements, no aggregates and no input, no BGP candidate is a connected route. -/
theorem bgpCandidates_protocol {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∀ y ∈ cands, y.protocol ≠ .connected := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hr⟩ | ⟨a, ha, _⟩ | ⟨l, _, k, _, xs, _, x, _, hi⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_protocol hr]; decide
  · rw [hann] at ha; simp at ha
  · rcases importRoute_protocol hi with h | h <;> rw [h] <;> decide
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

/-- An origin's BGP candidates have a route of each network it redistributes from its main RIB. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ old.main) (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hyz : y ∈ zs := by
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[y])
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hmem hzs hyz
  obtain ⟨y'', hy'', hn''⟩ := localBest_network (p := p) hyo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy''))
  exact ⟨y', hy', (congrArg Prod.fst hk).trans hn''⟩

/-- A router sends, over a session without add-path, the export of each best path that it keeps
for export: originated, with exports from the BGP RIB, or active in its main RIB. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · rcases hkeep with hkeep | hkeep
      · simp only [Bool.and_eq_true] at hkeep
        simp [hkeep, he, bind, Except.bind, pure, Except.pure]
      · simp [hkeep, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end LeanBatfish.Model
