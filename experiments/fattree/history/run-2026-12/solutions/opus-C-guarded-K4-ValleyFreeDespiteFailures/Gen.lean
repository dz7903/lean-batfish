import LeanBatfishLib

/-!
# General facts about one router's update

Small facts about the definitions of `LeanBatfish.Model.Router` that the CB-graph's conditions
use: what a router sends (`exports_mem'`), what its BGP RIB keeps (`localBest_network`,
`best_unique`), what its main RIB holds (`mainRib_nonRouting`) and where candidates come from
(`bgpCandidates_orig`).
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model Reasoning

/-- A router sends, over a session without add-path, the export of each best path that is
active in its main RIB or that it originated (for routers that export from the BGP RIB). -/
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
    · rcases hkeep with h | h
      · simp only [Bool.and_eq_true] at h
        simp [h, he, bind, Except.bind, pure, Except.pure]
      · simp [h, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Choosing among locally originated routes keeps a route for each network. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map BgpAttrs.originMechanism).getD .learned
        match acc.findIdx? fun (o : Route) => o.network == r.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this l _ (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    apply ih
    -- One step keeps a route of each network it had, and has one of `a`'s.
    have step : ∀ n, (n = a.network ∨ ∃ y ∈ acc, y.network = n) →
        ∃ y ∈ (match acc.findIdx? fun (o : Route) => o.network == a.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned ==
              (a.bgp.map BgpAttrs.originMechanism).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
              then acc.set! i a else acc), y.network = n := by
      intro n hn
      split
      · rcases hn with rfl | ⟨y, hy, rfl⟩
        · exact ⟨a, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        split
        · rw [Array.set!_eq_setIfInBounds]
          rcases hn with rfl | ⟨y, hy, rfl⟩
          · exact ⟨a, Array.mem_setIfInBounds hlt, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
            by_cases hij : i = j
            · subst hij
              exact ⟨a, Array.mem_setIfInBounds hlt, hpi.1.symm⟩
            · refine ⟨acc[j], ?_, rfl⟩
              have hj' : j < (acc.setIfInBounds i a).size := by simpa using hj
              have := Array.getElem_mem hj'
              rw [Array.getElem_setIfInBounds hj, if_neg hij] at this
              exact this
        · rcases hn with rfl | ⟨y, hy, rfl⟩
          · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
          · exact ⟨y, hy, rfl⟩
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (step _ (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (step _ (Or.inr h))

/-- The BGP RIB's best paths: one per network. -/
theorem best_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {x y : Route}
    (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  have hyq := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have : p = q := hxp.symm.trans (hn.trans hyq)
  subst this
  rw [hp] at hq
  exact Option.some.inj hq

/-- The main RIB holds only routing routes. -/
theorem mainRib_nonRouting {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

/-- A route redistributed from the old main RIB gives a candidate of its network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x z : Route} (hx : x ∈ old.main)
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_network p hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hyn]

end FatTree.Guarded.K4.Proof
