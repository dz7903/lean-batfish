import LeanBatfishLib

/-!
# Generic facts about a router's update, used by the proof
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- `localBest` keeps a route of every network it is given one for. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned == mech with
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
    -- What one step keeps.
    have step : ∀ (z : Route), (z = a ∨ z ∈ acc) →
        ∃ y ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned ==
              (a.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map (fun (b : BgpAttrs) => b.originMechanism)).getD .learned) a acc[i]!
              then acc.set! i a else acc), y.network = z.network := by
      intro z hz
      split
      · rcases hz with rfl | hz
        · exact ⟨z, Array.mem_push_self, rfl⟩
        · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, _⟩ := hi'
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        split
        · rcases hz with rfl | hz
          · refine ⟨z, ?_, rfl⟩
            simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
            exact Array.mem_set hlt
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
            by_cases hij : i = j
            · subst hij
              refine ⟨a, ?_, hpi.1.symm⟩
              simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
              exact Array.mem_set hlt
            · refine ⟨acc[j], ?_, rfl⟩
              simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
              exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj,
                by rw [Array.getElem_set_ne hlt hj hij]⟩
        · rcases hz with rfl | hz
          · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
          · exact ⟨z, hz, rfl⟩
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (step _ (Or.inl rfl))
      · exact Or.inl h
    · obtain ⟨y', hy', hyy⟩ := step y (Or.inr hy)
      exact Or.inr ⟨y', hy', hyy.trans hyx⟩


/-- A router sends, over a session without add-path, the export of each best path active in
its main RIB, or that it originated itself when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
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
    · rcases hact with hact | ⟨h1, h2⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- **Originated candidates**: a route the router redistributes from its old main RIB gives a
candidate of the BGP RIB for the same network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := by
      simpa [bgpOrigination] using hm
    obtain ⟨zs, hzs⟩ := collect_each horig hm'
    refine collect_mem horig hm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z, hz, hzn⟩ := localBest_network p hyo
  obtain ⟨w, hw, hwz⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hz))
  refine ⟨w, hw, ?_⟩
  have := congrArg Prod.fst hwz
  simp only [sourceKey] at this
  rw [this, hzn]

end LeanBatfish.Model
