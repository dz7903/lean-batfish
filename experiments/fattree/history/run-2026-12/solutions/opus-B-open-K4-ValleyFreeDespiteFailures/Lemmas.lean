import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph's verification conditions
-/

namespace LeanBatfish.Model

open Reasoning Policy

set_option linter.unusedSimpArgs false

/-- The main RIB keeps a routing route of the best key, admin 0 and metric 0. -/
theorem mem_mainRib_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The main RIB keeps a routing route when every routing route offered for its prefix has its
key. -/
theorem mem_mainRib_sameKey {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (hsame : ∀ y ∈ rs, y.network = b.network → y.nonRouting = false →
      Rib.mainPreference y = Rib.mainPreference b) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hn : y.network = b.network
  · have := hsame y hy hn (by simpa using hynr)
    simp [hn, this, Rib.morePreferred]
  · simp [hn]

theorem exposed_single {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  unfold exposed; simp [h]

/-- Replacing an element by one of the same network keeps the networks. -/
theorem network_set! {acc : Array Route} {i : Nat} {r : Route}
    (hi : ∀ h : i < acc.size, acc[i].network = r.network) {w : Route} (hw : w ∈ acc) :
    ∃ w' ∈ acc.set! i r, w'.network = w.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, (hi hj).symm⟩
    rw [Array.set!_eq_setIfInBounds]
    exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hj, by simp⟩
  · refine ⟨acc[j], ?_, rfl⟩
    rw [Array.set!_eq_setIfInBounds]
    refine Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩
    exact Array.getElem_setIfInBounds_ne hj hij

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hy := Array.mem_toList_iff.mpr hy
  suffices ∀ (l : List Route) (acc : Array Route), (y ∈ l ∨ ∃ w ∈ acc, w.network = y.network) →
      ∃ z ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map BgpAttrs.originMechanism).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        z.network = y.network from this _ _ (Or.inl hy)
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
    -- After processing `a`, the networks of `acc` and `a` are present.
    have step : ∀ w, (w ∈ acc ∨ w = a) → ∃ w' ∈ (match acc.findIdx? fun (o : Route) => o.network == a.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned ==
              (a.bgp.map BgpAttrs.originMechanism).getD .learned with
        | none => acc.push a
        | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
            then acc.set! i a else acc), w'.network = w.network := by
      intro w hw
      split
      · rcases hw with hw | rfl
        · exact ⟨w, Array.mem_push_of_mem _ hw, rfl⟩
        · exact ⟨w, Array.mem_push_self, rfl⟩
      · rename_i i hi
        have hnet : ∀ h : i < acc.size, acc[i].network = a.network := by
          intro h
          have := Array.findIdx?_eq_some_iff_getElem.mp hi
          obtain ⟨h', hp, _⟩ := this
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          exact hp.1
        have hia : i < acc.size := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
        split
        · rcases hw with hw | rfl
          · exact network_set! hnet hw
          · obtain ⟨w', hw', hn⟩ := network_set! hnet (Array.getElem_mem hia)
            exact ⟨w', hw', hn.trans (hnet hia)⟩
        · rcases hw with hw | rfl
          · exact ⟨w, hw, rfl⟩
          · exact ⟨acc[i], Array.getElem_mem hia, hnet hia⟩
    rcases h with h | ⟨w, hw, hwn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (step y (Or.inr rfl)))
      · exact ih _ (Or.inl h)
    · obtain ⟨w', hw', hn⟩ := step w (Or.inl hw)
      exact ih _ (Or.inr ⟨w', hw', hn.trans hwn⟩)

/-- `exports_mem`, for a best path that is active or that the router originated itself and
exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : ((k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  have hk' : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s || (Rib.ofRoutes ks.main).isActive r) = true := by
    simp only [Bool.or_eq_true] at hkeep ⊢
    rcases hkeep with h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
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
    · simp only [hk', ite_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


/-- **Originated routes reach the candidates**: for a route the router redistributes from its
old main RIB, the candidates hold a route of the same source as a route originated for the same
network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ z ∈ cands, ∃ z', sourceKey z = sourceKey z' ∧ z'.network = y.network ∧
      ∃ name' mech' pol', (name', mech') ∈ bgpOrigination r.config p ∧
        name'.bind r.config.routingPolicies.find? = some pol' ∧
        ∃ x' ∈ old.main, Bgp.redistribute r.config p pol' mech' x' = .ok (some z') := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := by simpa [bgpOrigination] using hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z', hz', hz'n⟩ := localBest_network p hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hz') :
      z' ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨z, hz, z', hzk, hz'n, ?_⟩
  obtain ⟨⟨name', mech'⟩, hnm', zs, hzs, hzz⟩ := mem_collect horig (mem_localBest hz')
  simp only [] at hzs
  split at hzs
  · simp [pure, Except.pure] at hzs; subst hzs; simp at hzz
  · rename_i pol' hpol'
    obtain ⟨x', hx', ws, hws, hzw⟩ := mem_collect hzs hzz
    exact ⟨name', mech', pol', by simpa [bgpOrigination] using hnm', hpol', x',
      Array.mem_toList_iff.mp hx', mem_ret_toArray hws hzw⟩

end LeanBatfish.Model
