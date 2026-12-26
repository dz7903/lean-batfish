import experiments.fattree.runs.trial.StepOk

/-!
# Lemmas about one router's update, for the CB-graph of a destination

Facts about the BGP candidates and the main RIB that the CB-graph's verification conditions
need and the library does not state:

* a route with distance and metric 0 that is offered to the main RIB is in it
  (`mem_mainRib_zero`);
* over a session that advertises inactive routes, a router sends the export of each of its
  best paths (`exports_mem_adv`);
* the BGP candidates include, for a main-RIB route that the router redistributes, a route for
  its network (`cand_of_redistribute`);
* no BGP candidate is a connected route, when the router has no announcements, no aggregates
  and no input (`cands_not_connected`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-! ## The main RIB -/

theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro r' _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-! ## What a router sends -/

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

/-! ## The candidates of the BGP RIB -/

theorem foldl_keeps_network {α : Type} {f : Array Route → α → Array Route} {g : α → Route}
    (hf : ∀ acc a, (∀ z ∈ acc, ∃ y ∈ f acc a, y.network = z.network) ∧
      ∃ y ∈ f acc a, y.network = (g a).network) :
    ∀ (l : List α) (init : Array Route),
      (∀ a ∈ l, ∃ y ∈ l.foldl f init, y.network = (g a).network) ∧
      (∀ z ∈ init, ∃ y ∈ l.foldl f init, y.network = z.network) := by
  intro l
  induction l with
  | nil => intro init; exact ⟨by simp, fun z hz => ⟨z, hz, rfl⟩⟩
  | cons a as ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (f init a)
    refine ⟨fun b hb => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨y, hy, hyn⟩ := (hf init b).2
        obtain ⟨w, hw, hwn⟩ := ih2 y hy
        exact ⟨w, hw, hwn.trans hyn⟩
      · exact ih1 b hb
    · obtain ⟨y, hy, hyn⟩ := (hf init a).1 z hz
      obtain ⟨w, hw, hwn⟩ := ih2 y hy
      exact ⟨w, hw, hwn.trans hyn⟩

/-- Keeping one locally originated route per prefix and mechanism keeps a route for each
prefix. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_keeps_network (g := id) (fun init a => ?_) rs.toList #[]).1 x
    (Array.mem_toList_iff.mpr hx)
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨a, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hnet, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hnet
    split
    · refine ⟨fun z hz => ?_, ⟨a, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        by_cases hji : j = i
        · subst hji
          refine ⟨a, ?_, hnet.1.symm⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩
        · refine ⟨init[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by
            rw [Array.getElem_setIfInBounds_ne]; omega⟩
      · simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨init[i], Array.getElem_mem hlt, hnet.1⟩⟩
/-- The BGP candidates include, for each main-RIB route the router redistributes, a route for
its network. -/
theorem cand_of_redistribute {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ old.main) (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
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
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hyo : y ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y2, hy2, hy2n⟩ := localBest_network (p := p) hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs) (x := y2)
    (Array.mem_append_left _ (Array.mem_append_left _ hy2))
  exact ⟨c, hc, (congrArg Prod.fst hck).trans hy2n⟩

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

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; simp; done))
  all_goals
    rename_i o ho _
    subst h
    rw [process_protocol ho]
    first | (left; rfl) | (right; rfl) | simp_all

/-- No BGP candidate is a connected route, when the router has no announcements, no aggregates
and no input. -/
theorem cands_not_connected {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∀ y ∈ cands, y.protocol ≠ .connected := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨_, _, _, _, hr⟩ | ⟨a, ha, _⟩ | ⟨_, _, _, _, _, _, _, _, hi⟩ |
    ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_protocol hr]; decide
  · rw [hann] at ha; simp at ha
  · rcases importRoute_protocol hi with h | h <;> rw [h] <;> decide
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

end FatTree.Trial
