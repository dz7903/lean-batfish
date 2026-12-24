import LeanBatfishLib

/-!
# Facts about one router's update used by the proof
-/

namespace LeanBatfish.Model

open Reasoning Policy Std.Do

/-- The export condition `Router.exportPairs` uses, in the two forms the proof needs. -/
def keepB (k : Router) (ks : RouterState) (r : Route) : Bool :=
  (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes ks.main).isActive r

/-- `exports_mem`, for a best path that the router keeps for export (`keepB`). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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
    · unfold keepB at hkeep
      simp only [Bool.or_eq_true] at hkeep
      rcases hkeep with h | h
      · simp [h, he, bind, Except.bind, pure, Except.pure]
      · simp [h, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- `localBest` keeps a route of the network of each route it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {o : Route} (ho : o ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = o.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have ho := Array.mem_toList_iff.mpr ho
  suffices ∀ (l : List Route) (acc : Array Route),
      (o ∈ l ∨ ∃ j, ∃ hj : j < acc.size, acc[j].network = o.network) →
      ∃ j, ∃ hj : j < (l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc).size,
        (l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc)[j].network
          = o.network by
    obtain ⟨j, hj, h⟩ := this _ _ (Or.inl ho)
    exact ⟨_, Array.getElem_mem hj, h⟩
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
    -- the step on `a`
    have key : ∀ (acc' : Array Route), (∃ j, ∃ hj : j < acc'.size, acc'[j].network = o.network) →
        ∀ i, acc'.findIdx? (fun o => o.network == a.network &&
          (o.bgp.map (·.originMechanism)).getD .learned ==
            (a.bgp.map (·.originMechanism)).getD .learned) = some i →
        ∃ j, ∃ hj : j < (acc'.set! i a).size, (acc'.set! i a)[j].network = o.network := by
      intro acc' ⟨j, hj, hjn⟩ i hi
      obtain ⟨hilt, hip, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      refine ⟨j, by simpa using hj, ?_⟩
      simp only [Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds hj]
      split
      · rename_i hij
        subst hij
        simp only [Bool.and_eq_true, beq_iff_eq] at hip
        rw [← hip.1, hjn]
      · exact hjn
    rcases h with h | ⟨j, hj, hjn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · -- `a` is `o`
        apply ih; right
        split
        · exact ⟨acc.size, by simp, by simp⟩
        · rename_i i hi
          split
          · have := Array.findIdx?_eq_some_iff_getElem.mp hi
            refine ⟨i, by simpa using this.1, ?_⟩
            simp [Array.set!_eq_setIfInBounds, this.1]
          · have := Array.findIdx?_eq_some_iff_getElem.mp hi
            refine ⟨i, this.1, ?_⟩
            have h2 := this.2.1
            simp only [Bool.and_eq_true, beq_iff_eq] at h2
            exact h2.1
      · exact ih _ (Or.inl h)
    · apply ih; right
      split
      · exact ⟨j, by simp; omega, by simp [Array.getElem_push, hj, hjn]⟩
      · rename_i i hi
        split
        · exact key acc ⟨j, hj, hjn⟩ i hi
        · exact ⟨j, hj, hjn⟩

/-- A route redistributed from the old main RIB gives a candidate of its network. -/
theorem origin_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hpol : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hfind : name.bind r.config.routingPolicies.find? = some pol) {x o : Route}
    (hx : x ∈ old.main) (ho : Bgp.redistribute r.config p pol mech x = .ok (some o)) :
    ∃ y ∈ cands, y.network = o.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hpol' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hpol
  obtain ⟨zs, hzs⟩ := collect_each horig hpol'
  simp only [hfind] at hzs
  have hoz : o ∈ zs := collect_mem hzs (x := x) (zs := #[o]) (Array.mem_toList_iff.mpr hx)
    (by simp [ho, bind, Except.bind, pure, Except.pure]) (by simp)
  have hoo : o ∈ originated := collect_mem horig hpol' (by simp only [hfind]; exact hzs) hoz
  obtain ⟨y, hy, hyn⟩ := localBest_network p hoo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) :
      y ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hyn]

theorem mem_mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y ∈ rs ∧ y.nonRouting = false := by
  unfold mainRib at hy
  have := Array.mem_filter.mp (mem_bestBy hy)
  exact ⟨this.1, by simpa using this.2⟩

/-- A route for a prefix containing the next hop of `z`. -/
def coverB' (c z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => c.network == Prefix.make nh c.network.len
  | _ => true

/-- A next hop covered by a routing route offered to a main RIB of forwarding routes
resolves. -/
theorem resolved_of_cover {rs : Array Route} {c z : Route} (hc : c ∈ rs)
    (hcnr : c.nonRouting = false) (hfwd : ∀ y ∈ mainRib rs, y.nonForwarding = false)
    (hcov : coverB' c z = true) : resolvedIn (Rib.ofRoutes (mainRib rs)) z = true := by
  unfold resolvedIn
  unfold coverB' at hcov
  split
  · rename_i nh hnh
    rw [hnh] at hcov
    simp only [beq_iff_eq] at hcov
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, hc, rfl, hcnr⟩
    have := resolvable_mainRib hy (hfwd y hy) (ip := nh) (len := c.network.len.val)
      c.network.len.isLt (by rw [hyn]; exact hcov)
    simp [this]
  · rfl

/-- A route of BGP's protocols. -/
def protoB (x : Route) : Bool := x.protocol == .bgp || x.protocol == .ibgp

theorem redistribute_proto {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    protoB y = true := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h
      rw [protoB, process_protocol ho]
      simp [Bgp.fromMainRib]
    · cases h

theorem process_proto_spec (ctx : Context) (policy : RoutingPolicy) (output : Route) :
    ⦃⌜True⌝⦄ Policy.process ctx policy output ⦃⇓? o => ⌜o.output.protocol = output.protocol⌝⦄ :=
  except_spec fun _ h => process_protocol h

set_option mvcgen.warning false in
theorem importRoute_proto {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : protoB y = true := by
  refine except_result (Q := fun y => ∀ z, y = some z → protoB z = true) ?_ h y rfl
  mvcgen [Bgp.importRoute, process_proto_spec]
  all_goals simp_all +zetaDelta [protoB]
  all_goals (try split) <;> simp_all

/-- With no input, and no announcement or aggregate in the block, every candidate in the block
is a BGP route. -/
theorem cand_proto {block : Prefix → Bool} {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements.all (outsideB block ·.network) = true)
    (hagg : p.aggregates.all (outsideB block ·.network) = true)
    {y : Route} (hy : y ∈ cands) (hin : block y.network = true) : protoB y = true := by
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hr⟩ | ⟨a, ha, hr⟩ |
      ⟨l, _, k, _, xs, _, x, _, hr⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hyy⟩
  · exact redistribute_proto hr
  · simp only [Array.all_eq_true'] at hann
    have := outside_of_outsideB (hann a ha)
    rw [← announcementRoute_network hr] at this
    exact absurd hin this
  · exact importRoute_proto hr
  · simp at ha
  · obtain ⟨a, ha, hn⟩ := aggregateRoutes_network hys y hyy
    simp only [Array.all_eq_true'] at hagg
    have := outside_of_outsideB (hagg a ha)
    rw [← hn] at this
    exact absurd hin this

end LeanBatfish.Model
