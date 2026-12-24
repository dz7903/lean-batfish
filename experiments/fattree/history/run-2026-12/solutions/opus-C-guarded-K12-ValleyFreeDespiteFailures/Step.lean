import LeanBatfishLib

/-!
# What one update of a router does with the destination

Lemmas about the model, for the CB-graph's conditions: a router sends a best path it keeps
(`exports_mem'`), originates a route from its main RIB (`localBest_network`), and a route it
receives and whose next hop resolves leads to a best path for its prefix (`best_of_received`).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- `exports_mem` for any best path the router keeps for export: active in the main RIB, or
originated by itself on a router that exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s || (Rib.ofRoutes ks.main).isActive r) = true)
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · simp only [hkeep, ↓reduceIte]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Local origination keeps a route for each prefix it is offered one for. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- After the step, `acc` still has a route for every prefix it had, and one for `a`'s.
    have key : ∀ q, (q = a.network ∨ ∃ y ∈ acc, y.network = q) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc), y.network = q := by
      intro q hq
      simp only []
      split
      · rcases hq with rfl | ⟨y, hy, rfl⟩
        · exact ⟨a, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · -- `a` replaces the route at `i`, which has `a`'s prefix.
          rcases hq with rfl | ⟨y, hy, rfl⟩
          · exact ⟨a, by simp [Array.set!, Array.mem_setIfInBounds, hlt], rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
            by_cases hij : i = j
            · subst hij
              exact ⟨a, by simp [Array.set!, Array.mem_setIfInBounds, hlt], hpi.1.symm⟩
            · refine ⟨acc[j], ?_, rfl⟩
              rw [Array.mem_iff_getElem]
              refine ⟨j, by simp [Array.set!, hj], ?_⟩
              exact Array.getElem_setIfInBounds_ne hj hij
        · rcases hq with rfl | h
          · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
          · exact h
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (key _ (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (key _ (Or.inr h))

/-- **A route received over a link leads to a best path for its prefix**: when the neighbor's
export holds a route that the router imports and whose next hop resolves. -/
theorem best_of_received {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess}
    (hp : r.bgp = some p) {l : BgpLink} (hl : l ∈ r.bgpLinks) {k : Router}
    (hk : net[l.sender]? = some k) {q : Prefix}
    (hsend : ∀ xs, k.exports (X l.sender) l.session.reverse = .ok xs → ∃ x ∈ xs, ∃ z,
      Bgp.importRoute r.config l.session x = .ok (some z) ∧
      resolvedIn (Rib.ofRoutes (X r.index).main) z = true ∧ z.network = q) :
    ∃ b ∈ st.bgpBest, b.network = q := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨x, hx, z, hz, hres', hq⟩ := hsend xs hxs
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs x hx z hz hres'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
      (X r.index).bgp cands).2 := congrArg Prod.snd hres
  refine ⟨b, hbest ▸ hb, ?_⟩
  rw [hbn, ← hq]
  exact congrArg Prod.fst hyk

/-- **A route originated from the main RIB leads to a best path for its prefix.** -/
theorem best_of_originated {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess}
    (hp : r.bgp = some p) {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]))
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ (X r.index).main)
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ b ∈ st.bgpBest, b.network = y.network := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hyc : ∃ y' ∈ cands, y'.network = y.network := by
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horig, hc⟩ := bind_ok hc
    obtain ⟨announced, _, hc⟩ := bind_ok hc
    obtain ⟨received, _, hc⟩ := bind_ok hc
    obtain ⟨external, _, hc⟩ := bind_ok hc
    obtain ⟨aggs, _, hc⟩ := bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    subst hc
    have hyo : y ∈ originated := by
      obtain ⟨zs, hzs⟩ := collect_each horig hm
      refine collect_mem horig hm hzs ?_
      simp only [hpol] at hzs
      exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
        (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
    obtain ⟨y1, hy1, hy1n⟩ := localBest_network p hyo
    obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
      (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
    exact ⟨y2, hy2, (congrArg Prod.fst hy2k).trans hy1n⟩
  obtain ⟨y', hy', hy'n⟩ := hyc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
      (X r.index).bgp cands).2 := congrArg Prod.snd hres
  exact ⟨b, hbest ▸ hb, hbn.trans hy'n⟩

/-- **A best path in the block is active, or another of the same prefix is**: when the router's
other routes for the block are outside it and its BGP RIB exposes only its best paths. -/
theorem active_of_best {block : Prefix → Bool} {P : Nat → Route → Prop}
    {M : Nat → Ip → Route → Prop} {N : Network} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step N.routers X input = .ok st)
    (hc : BlockRouterP N block P M r)
    (hbase : r.base.all (outsideB block ·.network) = true)
    (hold : KeepsBlockP block (P r.index) (X r.index))
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlockP block (P l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlockP block (P l.sender) (X l.sender))
    (hmp : ∀ p, r.bgp = some p → (Bgp.ribSettings p).multipath = false)
    {b : Route} (hb : b ∈ st.bgpBest) (hbn : block b.network = true) (hnr : b.nonRouting = false) :
    ∃ y ∈ st.bgpBest, y.network = b.network ∧ (Rib.ofRoutes st.main).isActive y = true := by
  obtain ⟨others, hout, hmain⟩ := step_main_blockP h hc hbase hold hospf hisis
  cases hp : r.bgp with
  | none =>
    obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
    unfold Router.bgpStep at hbgp
    simp only [hp, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbgp
    rw [← hbgp.2] at hb; simp at hb
  | some p =>
    have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      simp [exposed, hmp p hp]
    simp only [hp, hexp] at hmain
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
      ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩), rfl, hnr⟩
    have hy' := mem_mainRib hy
    rcases Array.mem_append.mp hy' with hyo | hyb
    · exact absurd (show block y.network = true by rw [hyn]; exact hbn) (hout y hyo)
    · refine ⟨y, (Array.mem_filter.mp hyb).1, hyn, ?_⟩
      rw [hmain]
      exact isActive_mainRib hy

/-- The main RIB keeps every base route of distance and metric 0 (connected routes). -/
theorem base_in_main {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) {c : Route} (hc : c ∈ r.base)
    (ha : c.admin = 0) (hm : c.metric = 0) (hnr : c.nonRouting = false) :
    (∃ rs, st.main = mainRib rs) ∧ c ∈ st.main := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨⟨_, hmain⟩, ?_⟩
  rw [hmain]
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨?_, by simp [hnr]⟩, ?_⟩)
  · simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  · simp only [Array.all_eq_true']
    intro y _
    simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- Redistribution makes BGP routes. -/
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

/-- An import makes a BGP route. -/
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol ≠ .connected := by
  unfold Bgp.importRoute at h
  cases hb : r.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    split at h
    · simp [pure, Except.pure] at h
    cases hn : r.nextHopIp? with
    | none => simp [hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | some nh =>
      simp only [hn, bind, Except.bind] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h; split <;> simp
      · obtain ⟨o, ho, h⟩ := bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        split at h
        · cases h; rw [process_protocol ho]; split <;> simp
        · cases h

/-- The candidates of a router without announcements, aggregates or input are not connected
routes. -/
theorem cands_not_connected {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) (hin : input = #[]) :
    ∀ y ∈ cands, y.protocol ≠ .connected := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨_, _, _, _, hr⟩ | ⟨a, ha, _⟩ | ⟨_, _, _, _, _, _, _, _, hi⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_protocol hr]; simp
  · rw [hann] at ha; simp at ha
  · exact importRoute_protocol hi
  · rw [hin] at ha; simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

end FatTree.Guarded.K12.Trial
