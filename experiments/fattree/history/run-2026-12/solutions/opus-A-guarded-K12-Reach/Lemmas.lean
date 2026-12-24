import LeanBatfishLib

/-!
# General lemmas about router updates used by the proof
-/

set_option linter.deprecated false

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model Reasoning Policy

/-- `localBest` keeps a route for every network it is offered one for. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize hf : (fun (acc : Array Route) (r : Route) =>
    let mech := (r.bgp.map (·.originMechanism)).getD .learned
    match acc.findIdx? fun o => o.network == r.network &&
        (o.bgp.map (·.originMechanism)).getD .learned == mech with
    | none => acc.push r
    | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) = f
  -- One step keeps the networks present and adds the new route's.
  have hstep : ∀ acc r, (∀ n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ f acc r, y.network = n) ∧
      ∃ y ∈ f acc r, y.network = r.network := by
    intro acc r
    subst hf
    simp only []
    split
    · exact ⟨fun n ⟨y, hy, hn⟩ => ⟨y, Array.mem_push_of_mem _ hy, hn⟩,
        r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      have hget : acc[i]! = acc[i] := by simp [hlt]
      split
      · refine ⟨fun n ⟨y, hy, hn⟩ => ?_, r, ?_, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
          by_cases hij : i = j
          · subst hij
            refine ⟨r, ?_, ?_⟩
            · show r ∈ acc.setIfInBounds i r
              exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt,
                by rw [Array.getElem_setIfInBounds hlt]; simp⟩
            · rw [← hn, hpi.1]
          · refine ⟨acc[j], ?_, hn⟩
            show acc[j] ∈ acc.setIfInBounds i r
            exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj,
              by rw [Array.getElem_setIfInBounds hj]; simp [hij]⟩
        · show r ∈ acc.setIfInBounds i r
          exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt,
            by rw [Array.getElem_setIfInBounds hlt]; simp⟩
      · exact ⟨fun n h => h, acc[i], Array.getElem_mem hlt, hpi.1⟩
  suffices ∀ (l : List Route) (acc : Array Route),
      (∃ y ∈ acc, y.network = x.network) ∨ x ∈ l → ∃ y ∈ l.foldl f acc, y.network = x.network from
    this _ _ (Or.inr hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · exact Or.inl ((hstep acc a).1 _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (hstep acc x).2
      · exact Or.inr h

/-- A routing route is in the main RIB when every routing route offered for its network has
its distance and metric. -/
theorem mem_mainRib_sameKey {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hkey : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.mainPreference y = Rib.mainPreference s) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    rw [hkey y hy hyn (by simpa using hynr)]
    simp [Rib.morePreferred]
  · exact Or.inl hyn

/-- A router sends, over a session without add-path, the export of each best path that its
export filter keeps. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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
    · simp only [Bool.or_eq_true] at hkeep
      simp [he, bind, Except.bind, pure, Except.pure]
      intro h1 h2 h3
      rcases hkeep with ((h | h) | h) | h
      · rw [h1] at h; cases h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨ha, hb⟩ := h
        cases hr : r.bgp with
        | none => rw [hr] at hb; cases hb
        | some x => rw [hr] at hb; simp at hb; exact absurd hb (h2 ha x hr)
      · rw [h3] at h; cases h
      · exact h
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


/-- The routes a router originates by redistribution. -/
def originatedBy (r : Router) (p : BgpProcess) (old : RouterState) : EvalM (Array Route) :=
  Router.collect (bgpOrigination r.config p) fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | none => pure #[]
    | some pol => Router.collect old.main.toList fun x =>
      return (← Bgp.redistribute r.config p pol mech x).toArray

/-- The candidates include a route from the source of each locally originated route that
`localBest` keeps. -/
theorem cands_local {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands) :
    ∃ originated, originatedBy r p old = .ok originated ∧
      ∀ y ∈ localBest p originated, ∃ c ∈ cands, sourceKey c = sourceKey y := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨originated, horig, fun y hy =>
    evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hy))⟩

theorem mem_originated {r : Router} {p : BgpProcess} {old : RouterState} {orig : Array Route}
    (h : originatedBy r p old = .ok orig) {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x y : Route}
    (hx : x ∈ old.main) (hred : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    y ∈ orig := by
  obtain ⟨zs, hzs⟩ := collect_each h hm
  refine collect_mem h hm hzs ?_
  simp only [hpol] at hzs
  exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
    (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)

theorem originated_from {r : Router} {p : BgpProcess} {old : RouterState} {orig : Array Route}
    (h : originatedBy r p old = .ok orig) {y : Route} (hy : y ∈ orig) :
    ∃ name mech pol x, (name, mech) ∈ bgpOrigination r.config p ∧
      name.bind r.config.routingPolicies.find? = some pol ∧ x ∈ old.main ∧
      Bgp.redistribute r.config p pol mech x = .ok (some y) := by
  obtain ⟨⟨name, mech⟩, hm, zs, hzs, hy⟩ := mem_collect h hy
  simp only [] at hzs
  split at hzs
  · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
  · rename_i pol hpol
    obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
    exact ⟨name, mech, pol, x, hm, hpol, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩

end FatTree.Guarded.K12.Proof
