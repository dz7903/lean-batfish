import experiments.fattree.runs.trial.Defs

/-!
# Lemmas about one router's update, for the fat tree's CB-graph

Facts the verification conditions of the CB-graph need and the library does not state:

* the import policy of a session that starts by refusing a route-filter list refuses, whatever
  the rest of the route, every route for a network in the list (`importRoute_rejects`); so
  leaving out the announcements for the destination does not change an update (`step_filter`);
* a router sends the export of each best path it keeps (`exports_mem'`, the library's
  `exports_mem` with the other conditions under which a route is sent);
* a router's own BGP routes survive `localBest` (`localBest_cover`);
* what reaches the BGP RIB is a route of the BGP protocols or not a routing route
  (`cands_kind`).
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree

/-! ## Refusing a route-filter list -/

theorem process_rejects {ctx : Context} {p : RoutingPolicy} {out : Route} {n : String}
    {fs : Array Statement} {l : RouteFilterList}
    (hp : p.statements =
      #[.ifThen (.matchPrefixSet (.named n)) #[.traceable #[.static .returnFalse]] fs])
    (hl : ctx.config.routeFilterLists.find? n = some l) (hn : l.permits ctx.original.network = true) :
    ∃ o, process ctx p out = .ok o ∧ o.accepted = false := by
  unfold process
  simp only [policyFuel, callPolicy.eq_2, hp, ← Array.forIn_toList, List.forIn_cons,
    List.forIn_nil, exec.eq_3, eval.eq_10, execAll.eq_2]
  simp [hl, hn, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
    Except.pure, read, ReaderT.read, ReaderT.run, StateT.run, MonadReader.read,
    MonadReaderOf.read, readThe, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
    exec.eq_19, exec.eq_2, execAll.eq_2, staticStatement]

theorem statements_of_toList {p : RoutingPolicy} {st : Statement} (h : p.statements.toList = [st]) :
    p.statements = #[st] := by
  rcases p with ⟨_, ⟨l⟩⟩
  simp only [List.toArray] at h ⊢
  simp_all

theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} (hc : rejectsB c s = true)
    {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs) {ip : Ip}
    (hnh : r.nextHopIp? = some ip) (hn : r.network = dst) :
    Bgp.importRoute c s r = .ok none := by
  unfold rejectsB at hc
  split at hc
  · rename_i pol hpol
    split at hc
    · rename_i n ts fs hst
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hts, hl⟩ := hc
      split at hts
      · rename_i inner hts'
        split at hts
        · rename_i hinner
          split at hl
          · rename_i l hl'
            have hts2 : ts = #[.traceable #[.static .returnFalse]] := by
              rcases ts with ⟨tl⟩; rcases inner with ⟨il⟩
              simp only [List.toArray] at hts' hinner; simp_all
            subst hts2
            have hst' := statements_of_toList hst
            unfold Bgp.importRoute
            simp only [hb, hnh, hpol]
            split
            · rfl
            · obtain ⟨o, ho, hacc⟩ := process_rejects (out := { r with
                admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp),
                nextHop := .ip ip, protocol := if s.isEbgp then .bgp else .ibgp
                bgp := some { attrs with
                  receivedFrom := .ip s.remoteIp,
                  srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
                  originMechanism := .learned
                  receivedFromRouteReflectorClient :=
                    !s.isEbgp && s.localEnd.af.routeReflectorClient } })
                (ctx := Bgp.policyContext c s .in r) hst' hl' (by
                  show l.permits r.network = true; rw [hn]; exact hl)
              simp [ho, hacc, bind, Except.bind, pure, Except.pure]
          · cases hl
        · cases hts
      · cases hts
    · cases hc
  · cases hc

/-! ## Leaving out what a router refuses -/

theorem collect_filter {α β : Type} (q : α → Bool) (f : α → EvalM (Array β)) :
    ∀ (l : List α), (∀ a ∈ l, q a = false → f a = .ok #[]) →
      Router.collect l f = Router.collect (l.filter q) f := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases hq : q a
    · rw [List.filter_cons_of_neg (by simp [hq])]
      simp only [Router.collect, h a List.mem_cons_self hq, ih', bind, Except.bind, pure,
        Except.pure]
      cases Router.collect (as.filter q) f <;> simp
    · rw [List.filter_cons_of_pos hq]
      simp only [Router.collect, ih']

/-- The input without the announcements for the destination. -/
def filt (x : Input) : Input := x.filter fun a => !blk a.2.network

theorem bgpStep_filter {net : Array Router} {r : Router} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input}
    (h : ∀ a ∈ input, blk a.2.network = true → ∀ e ∈ r.externalPeers,
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.bgpStep net X old oldMain input = r.bgpStep net X old oldMain (filt input) := by
  unfold Router.bgpStep filt
  rw [Array.toList_filter]
  split
  case h_2 => rfl
  dsimp only
  rw [collect_filter (fun a : Ip × Route => !blk a.2.network) _ input.toList]
  intro a ha hq
  obtain ⟨ip, x⟩ := a
  simp only [Bool.not_eq_false'] at hq
  simp only []
  split
  · rfl
  · rename_i ip' s he
    have hmem := List.mem_of_find?_eq_some (Array.find?_toList ▸ he)
    have := h (ip, x) (Array.mem_toList_iff.mp ha) hq (ip', s) (by simpa using hmem)
    simp only [] at this
    rw [this]
    rfl

theorem step_filter {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    (h : ∀ a ∈ input, blk a.2.network = true → ∀ e ∈ r.externalPeers,
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.step net X input = r.step net X (filt input) := by
  unfold Router.step
  simp only [bgpStep_filter (net := net) (X := X) h]

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree

/-! ## What a router sends -/

/-- A router sends, over a session without add-path, the export of each best path it keeps:
one active in its main RIB, or one it originated when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self))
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
    · rcases hkeep with hact | ⟨hb, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hb, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## Originated routes survive `localBest` -/

theorem foldl_cover (g : Array Route → Route → Array Route)
    (hg : ∀ acc a, (∃ w ∈ g acc a, w.network = a.network) ∧
      ∀ w ∈ acc, ∃ w' ∈ g acc a, w'.network = w.network) :
    ∀ (l : List Route) (acc : Array Route) (x : Route),
      (x ∈ l ∨ ∃ w ∈ acc, w.network = x.network) →
      ∃ w ∈ l.foldl g acc, w.network = x.network := by
  intro l
  induction l with
  | nil => intro acc x h; simpa using h
  | cons a as ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨w, hw, hn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hg acc x).1
      · exact Or.inl h
    · obtain ⟨w', hw', hn'⟩ := (hg acc a).2 w hw
      exact Or.inr ⟨w', hw', hn'.trans hn⟩

theorem localBest_cover {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_cover _ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  simp only []
  split
  · exact ⟨⟨a, Array.mem_push_self, rfl⟩, fun w hw => ⟨w, Array.mem_push_of_mem _ hw, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hni : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · refine ⟨⟨a, ?_, rfl⟩, fun w hw => ?_⟩
      · simp only [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
        by_cases hij : i = j
        · subst hij
          exact ⟨a, by simp only [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt,
            hni.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          rw [← Array.getElem_setIfInBounds_ne (a := a) hj hij]
          exact Array.getElem_mem _
    · exact ⟨⟨acc[i], Array.getElem_mem _, hni⟩, fun w hw => ⟨w, hw, rfl⟩⟩

/-! ## What reaches the BGP RIB -/

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) :
    y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; split <;> simp_all; done))
  all_goals first
    | (subst h; simp)
    | (rename_i ho _; subst h; rw [process_protocol ho]; split <;> simp)

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree

/-- What the BGP RIB can select: a route of the BGP protocols, or one not for the main RIB. -/
def Kind (y : Route) : Prop := y.nonRouting = true ∨ y.protocol = .bgp ∨ y.protocol = .ibgp

theorem cands_kind {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) {y : Route} (hy : y ∈ cands) :
    Kind y := by
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hr⟩ | ⟨a, ha, _⟩ | ⟨l, _, k, _, xs, _, x, _, hi⟩ |
      ⟨a, _, e, _, hi⟩ | ⟨ys, hys, hy⟩
  · exact Or.inl (redistribute_nonRouting hr)
  · rw [hann] at ha; simp at ha
  · exact Or.inr (importRoute_protocol hi)
  · exact Or.inr (importRoute_protocol hi)
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

/-- A route the router originates from its main RIB reaches its candidates, with its network. -/
theorem originated_mem {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hpm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x z : Route} (hx : x ∈ old.main) (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech)) (by
      unfold bgpOrigination at hpm; exact hpm)
    refine collect_mem horig (x := (name, mech)) (by unfold bgpOrigination at hpm; exact hpm) hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_cover (p := p) hzo
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hw) :
      w ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨y, hy, ?_⟩
  have : (sourceKey y).1 = (sourceKey w).1 := by rw [hyk]
  simp only [sourceKey] at this
  rw [this, hwn]

/-- A route of a main RIB is a routing route. -/
theorem nonRouting_of_mem_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

theorem mem_of_mem_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) : r ∈ rs := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  exact (Array.mem_filter.mp this).1

end FatTree.Open.K4.Proof
