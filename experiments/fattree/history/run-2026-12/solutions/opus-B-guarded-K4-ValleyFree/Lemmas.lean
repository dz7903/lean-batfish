import LeanBatfishLib

/-! Generic facts about a router's update, used by the CB-graph of `Solution`. -/

namespace LeanBatfish.Model

open Reasoning Policy

/-- `exports_mem`, with the whole condition under which a best path is sent. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : ((Rib.ofRoutes ks.main).isActive r ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self)) = true)
    {e : Route}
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
    · have hk : (s.advertiseInactive ||
          (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        simp only [Bool.or_eq_true] at hkeep ⊢
        rcases hkeep with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inr h))
      simp [hk, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The networks of an array, as a property: every route of `a` has one in `b`. -/
def NetsIn (a b : Array Route) : Prop := ∀ x ∈ a, ∃ y ∈ b, y.network = x.network

theorem localBest_step_nets (p : BgpProcess) (acc : Array Route) (r : Route) :
    let mech := (r.bgp.map (·.originMechanism)).getD .learned
    let acc' := match acc.findIdx? fun o => o.network == r.network &&
        (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    NetsIn acc acc' ∧ ∃ y ∈ acc', y.network = r.network := by
  intro mech acc'
  simp only [acc']
  split
  · exact ⟨fun x hx => ⟨x, Array.mem_push_of_mem _ hx, rfl⟩, ⟨r, by simp, rfl⟩⟩
  · rename_i i hi
    have hlt := Array.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨hlt, hpi, _⟩ := hlt
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · refine ⟨?_, ⟨r, ?_, rfl⟩⟩
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, hpi.1.symm⟩
          simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt, dite_true]
          exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt, dite_true]
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, by simp [Array.getElem_set, hij]⟩
      · simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt, dite_true]
        exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
    · exact ⟨fun x hx => ⟨x, hx, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx' : x ∈ rs.toList := Array.mem_toList_iff.mpr hx
  suffices h : ∀ (l : List Route) (init : Array Route), (∀ z ∈ l, ∃ y ∈ (l.foldl (fun acc r =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) init),
        y.network = z.network) ∧ NetsIn init (l.foldl (fun acc r =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) init) from
    (h _ _).1 x hx'
  intro l
  induction l with
  | nil => intro init; exact ⟨by simp, fun x hx => ⟨x, hx, rfl⟩⟩
  | cons a as ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := localBest_step_nets p init a
    obtain ⟨ih1, ih2⟩ := ih _
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · obtain ⟨y, hy, hyn⟩ := h2
        obtain ⟨w, hw, hwn⟩ := ih2 y hy
        exact ⟨w, hw, hwn.trans hyn⟩
      · exact ih1 z hz
    · intro z hz
      obtain ⟨y, hy, hyn⟩ := h1 z hz
      obtain ⟨w, hw, hwn⟩ := ih2 y hy
      exact ⟨w, hw, hwn.trans hyn⟩


/-- A route that an update's origination produces from its old main RIB gives a candidate of
the same network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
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
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  simp only [hpol] at hzs
  have hx' : x ∈ old.main.toList := Array.mem_toList_iff.mpr hx
  have hg : (do return (← Bgp.redistribute r.config p pol mech x).toArray : EvalM (Array Route)) =
      .ok #[y] := by
    simp [hy, bind, Except.bind, pure, Except.pure]
  have hyz : y ∈ zs := collect_mem hzs hx' hg (by simp)
  have hyo : y ∈ originated := collect_mem horig hnm' (by simp only [hpol]; exact hzs) hyz
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network p hyo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  exact ⟨y2, hy2, (congrArg Prod.fst hy2k).trans hy1n⟩

/-- A route of a main RIB is a routing route. -/
theorem nonRouting_of_mem_mainRib {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at h
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

end LeanBatfish.Model
