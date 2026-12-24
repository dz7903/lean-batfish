import LeanBatfishLib

/-!
# Facts about one router's update that the library does not state in this form

* `exports_mem_keep`: `exports_mem` for any best path the export keeps (also a locally
  originated one, which is not active in the main RIB);
* `localBest_network`: locally originated routes keep a route for each network;
* `bgpCandidates_orig`: a redistributed route leaves a candidate for its network.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- A router sends, over a session without add-path, the export of each best path that its
export keeps. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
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
    · simp only [hkeep, if_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- One step of `localBest` keeps a route for network `n`, and adds one if the route is for
`n`. -/
theorem localBest_step (p : BgpProcess) (n : Prefix) (acc : Array Route) (a : Route)
    (hh : (∃ z ∈ acc, z.network = n) ∨ a.network = n) :
    ∃ z ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == a.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push a
      | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
      z.network = n := by
  simp only []
  split
  · rcases hh with ⟨z, hz, hzn⟩ | hzn
    · exact ⟨z, Array.mem_push_of_mem _ hz, hzn⟩
    · exact ⟨a, Array.mem_push_self, hzn⟩
  · rename_i i hi
    obtain ⟨hil, hpred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    split
    · by_cases han : a.network = n
      · refine ⟨a, ?_, han⟩
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.mem_iff_getElem]
        exact ⟨i, by simpa using hil, by simp⟩
      · rcases hh with ⟨z, hz, hzn⟩ | hzn
        · refine ⟨z, ?_, hzn⟩
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
          have hij : i ≠ j := by
            rintro rfl; exact han (hpred.1 ▸ hzn)
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, Array.getElem_setIfInBounds_ne hj hij⟩
        · exact absurd hzn han
    · rcases hh with ⟨z, hz, hzn⟩ | hzn
      · exact ⟨z, hz, hzn⟩
      · exact ⟨acc[i], Array.getElem_mem hil, by rw [hpred.1, hzn]⟩

theorem localBest_fold (p : BgpProcess) (n : Prefix) :
    ∀ (l : List Route) (acc : Array Route), ((∃ x ∈ l, x.network = n) ∨ ∃ z ∈ acc, z.network = n) →
      ∃ z ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        z.network = n := by
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with ⟨x, hx, _⟩ | h
    · cases hx
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases h with ⟨x, hx, hxn⟩ | h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ih _ (Or.inr (localBest_step p n acc x (Or.inr hxn)))
      · exact ih _ (Or.inl ⟨x, hx, hxn⟩)
    · exact ih _ (Or.inr (localBest_step p n acc a (Or.inl h)))

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  exact localBest_fold p x.network rs.toList #[] (Or.inl ⟨x, Array.mem_toList_iff.mpr hx, rfl⟩)

/-- A route redistributed from the main RIB leaves a candidate for its network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]))
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hm
    refine collect_mem horig hm hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_network (p := p) hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (x := w)
    (Array.mem_append_left _ (Array.mem_append_left _ hw))
  refine ⟨z, hz, ?_⟩
  have := congrArg Prod.fst hzk
  simp only [sourceKey] at this
  rw [this, hwn]

end LeanBatfish.Model
