import LeanBatfishLib

/-!
# Generic facts about updates used for `reach`
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- `exports_mem`, for a best path that is active in the main RIB or that the router
originated, when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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
    · rcases hkeep with hk | hk
      · simp only [Bool.and_eq_true] at hk
        simp [hk, he, bind, Except.bind, pure, Except.pure]
      · simp [hk, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- What a router imports is learned over BGP. -/
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals first
    | (subst h; simp; done)
    | (subst h; rename_i ho _; rw [process_protocol ho]; split <;> simp)

/-- A route that cannot be a candidate of a router without announcements, aggregates or
input: routing, and not learned over BGP. -/
def NonCand (u : Route) : Bool := !u.nonRouting && u.protocol != .bgp && u.protocol != .ibgp

theorem bgpCandidates_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) {y : Route} (hy : y ∈ cands) :
    NonCand y = false := by
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, _⟩ |
      ⟨l, _, k, _, xs, _, x, _, hx⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · simp [NonCand, redistribute_nonRouting hx]
  · rw [hann] at ha; simp at ha
  · rcases importRoute_protocol hx with h | h <;> simp [NonCand, h]
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

/-- A fold whose step keeps a route of each network of the accumulator and adds one of the
network of the new route keeps a route of each network it sees. -/
theorem fold_network (f : Array Route → Route → Array Route)
    (hkeep : ∀ acc a, ∀ z ∈ acc, ∃ y ∈ f acc a, y.network = z.network)
    (hself : ∀ acc a, ∃ y ∈ f acc a, y.network = a.network) {x : Route} :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (hself acc _))
      · exact ih _ (Or.inl h)
    · obtain ⟨y', hy', hyn⟩ := hkeep acc a y hy
      exact ih _ (Or.inr ⟨y', hy', hyn.trans hyx⟩)

theorem mem_set!_self {acc : Array Route} {i : Nat} (hi : i < acc.size) (a : Route) :
    a ∈ acc.set! i a := by
  simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
  have := Array.getElem_mem (xs := acc.set i a hi) (i := i) (by simp [hi])
  simpa using this

theorem set!_keeps {acc : Array Route} {i : Nat} (hi : i < acc.size) {a : Route}
    (ha : a.network = acc[i].network) : ∀ z ∈ acc, ∃ y ∈ acc.set! i a, y.network = z.network := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
  by_cases hji : j = i
  · subst hji
    exact ⟨a, mem_set!_self hi a, ha⟩
  · refine ⟨acc[j], ?_, rfl⟩
    simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
    exact Array.mem_iff_getElem.mpr ⟨j, by simp [hj], by simp [Array.getElem_set, Ne.symm hji]⟩

/-- `localBest` keeps a route of each network it is offered. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_network _ ?_ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  · intro acc a z hz
    dsimp only
    split
    · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
    · rename_i i hi
      obtain ⟨hil, hip, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hip
      split
      · exact set!_keeps hil hip.1.symm z hz
      · exact ⟨z, hz, rfl⟩
  · intro acc a
    dsimp only
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hil, hip, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hip
      split
      · exact ⟨a, mem_set!_self hil a, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hil, hip.1⟩

/-- A route of a main RIB was offered to it. -/
theorem mem_of_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) : r ∈ rs := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  exact (Array.mem_filter.mp this).1

end LeanBatfish.Model

namespace LeanBatfish.Model

theorem nonRouting_of_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

/-- What a redistribution policy originates from the old main RIB gives a candidate of the
same network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {w : Route} (hw : Bgp.redistribute r.config p pol mech x = .ok (some w)) :
    ∃ y ∈ cands, y.network = w.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hwo : w ∈ originated := by
    have hzs : Router.collect old.main.toList (fun x => do
        return (← Bgp.redistribute r.config p pol mech x).toArray) = .ok
          (match Router.collect old.main.toList (fun x => do
            return (← Bgp.redistribute r.config p pol mech x).toArray) with
          | .ok v => v | .error _ => #[]) := by
      cases hc : Router.collect old.main.toList (fun x => do
          return (← Bgp.redistribute r.config p pol mech x).toArray) with
      | ok v => rfl
      | error e =>
        exfalso
        obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech)) (by
          unfold bgpOrigination at hnm; exact hnm)
        simp only [hpol] at hzs
        rw [hc] at hzs
        cases hzs
    refine collect_mem horig (x := (name, mech)) (by unfold bgpOrigination at hnm; exact hnm)
      (by simp only [hpol]; exact hzs) ?_
    refine collect_mem hzs (x := x) (zs := #[w]) (Array.mem_toList_iff.mpr hx) ?_ (by simp)
    simp [hw, bind, Except.bind, pure, Except.pure]
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network (p := p) hwo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (x := y1) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, ?_⟩
  have : y2.network = y1.network := congrArg (·.1) hy2k
  rw [this, hy1n]

end LeanBatfish.Model
