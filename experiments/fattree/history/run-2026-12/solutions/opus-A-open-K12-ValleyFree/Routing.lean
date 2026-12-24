import LeanBatfishLib

/-!
# Facts about one router's update used by the liveness proof
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- A route of least main-RIB preference is in the main RIB. -/
theorem mem_mainRib_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (ha : c.admin = 0)
    (hm : c.metric = 0) (hnr : c.nonRouting = false) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The best paths of a BGP RIB have one route per prefix. -/
theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  have hyq := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have : p = q := by rw [← hxp, ← hyq, hn]
  subst this
  rw [hp] at hq
  exact Option.some.inj hq

/-- A router sends, over a session without add-path, the export of each best path it keeps. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self)) {e : Route}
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
    · rcases hkeep with hact | ⟨hexp, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


theorem set_witness {acc : Array Route} {i : Nat} {r y : Route} (hi : i < acc.size)
    (hnet : acc[i].network = r.network) (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, hnet.symm⟩
    exact Array.mem_setIfInBounds hi
  · refine ⟨acc[j], ?_, rfl⟩
    have : (acc.set! i r)[j]'(by simp [hj]) = acc[j] := by
      exact Array.getElem_setIfInBounds_ne hj hij
    rw [← this]
    exact Array.getElem_mem _

/-- Locally originated routes keep a route of each network. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route), (∀ z, (z ∈ l ∨ ∃ y ∈ acc, y.network = z.network) →
      ∃ y ∈ l.foldl (fun (acc : Array Route) (r : Route) =>
        let mech := (r.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned
        match acc.findIdx? fun (o : Route) => o.network == r.network &&
            (o.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = z.network) from this l #[] x (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc z h; simpa using h
  | cons a as ih =>
    intro acc z h
    simp only [List.foldl_cons]
    apply ih
    -- every route seen so far keeps a witness after the step for `a`
    have step : ∀ w, (w = a ∨ ∃ y ∈ acc, y.network = w.network) →
        ∃ y ∈ (match acc.findIdx? fun (o : Route) => o.network == a.network &&
            (o.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned ==
              (a.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned) a acc[i]!
              then acc.set! i a else acc), y.network = w.network := by
      intro w hw
      split
      · rcases hw with rfl | ⟨y, hy, hyn⟩
        · exact ⟨w, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
      · rename_i i hi
        have hlt := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        have hnet : acc[i].network = a.network := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · rcases hw with rfl | ⟨y, hy, hyn⟩
          · obtain ⟨y', hy', hn⟩ := set_witness hlt hnet (Array.getElem_mem hlt)
            exact ⟨y', hy', hn.trans hnet⟩
          · obtain ⟨y', hy', hn⟩ := set_witness hlt hnet hy
            exact ⟨y', hy', hn.trans hyn⟩
        · rcases hw with rfl | ⟨y, hy, hyn⟩
          · exact ⟨acc[i], Array.getElem_mem hlt, hnet⟩
          · exact ⟨y, hy, hyn⟩
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (step z (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (step z (Or.inr h))


/-- A route redistributed from the old main RIB by one of the origination policies gives a
candidate for its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hexp : r.config.exportBgpFromBgpRib = true) {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ old.main)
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
  have hyo : y ∈ originated := by
    simp only [hexp, ↓reduceIte] at horig
    obtain ⟨zs, hz⟩ := collect_each horig (x := (p.redistributionPolicy, .redistribute)) (by simp)
    refine collect_mem horig (x := (p.redistributionPolicy, .redistribute)) (by simp) hz ?_
    simp only [hpol] at hz
    exact collect_mem hz (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hn1⟩ := localBest_network (p := p) hyo
  obtain ⟨y2, hy2, hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hn1]


theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {x z : Route}
    (h : Bgp.importRoute c s x = .ok (some z)) : z.protocol ≠ .connected := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hb, hc, pure, Except.pure, bind, Except.bind] at h
    · cases hn : x.nextHopIp? with
      | none => simp [hb, hc, hn, pure, Except.pure, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at h
      | some nh =>
        simp only [hb, hc, hn, pure, Except.pure, bind, Except.bind, Bool.false_eq_true,
          ↓reduceIte] at h
        split at h
        · simp only [Except.ok.injEq, Option.some.injEq] at h
          subst h
          split <;> simp
        · split at h
          · cases h
          · rename_i o ho
            simp only [Except.ok.injEq] at h
            split at h
            · simp only [Option.some.injEq] at h
              subst h
              rw [Policy.process_protocol ho]
              split <;> simp
            · cases h

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol ≠ .connected := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [Policy.process_protocol ho]; simp [Bgp.fromMainRib]
    · cases h

/-- No candidate of the BGP RIB is a connected route, for a router without announcements and
aggregates. -/
theorem cands_not_connected {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) {y : Route} (hy : y ∈ cands) :
    y.protocol ≠ .connected := by
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hr⟩ | ⟨a, ha, _⟩ | ⟨l, _, k, _, xs, _, x, _, hi⟩ |
    ⟨a, _, e, _, hi⟩ | ⟨ys, hys, hy⟩
  · exact redistribute_protocol hr
  · rw [hann] at ha; simp at ha
  · exact importRoute_protocol hi
  · exact importRoute_protocol hi
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

end FatTree.Trial
