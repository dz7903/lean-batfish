import LeanBatfishLib

/-!
# Generic facts about one router's update, used by the CB-graph's verification conditions
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model Reasoning Policy

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for export (`Router.exportPairs`): active in its main RIB, or originated by itself when
it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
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

/-- The main RIB holds no non-routing route. -/
theorem mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hy)).1
  simpa using (Array.mem_filter.mp this).2

/-- A routing route of distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {c : Route} (hc : c ∈ rs)
    (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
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
    -- After the step, `a`'s network and every network of `acc` still have a route.
    have step : ∀ net, (net = a.network ∨ ∃ y ∈ acc, y.network = net) →
        ∃ y ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push a
          | some i => if localBest.less p mech a
              acc[i]! then acc.set! i a else acc), y.network = net := by
      intro net hnet
      simp only []
      split
      · rcases hnet with rfl | ⟨y, hy, rfl⟩
        · exact ⟨a, by simp, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hnet_i, _⟩ := hi'
        simp only [Bool.and_eq_true, beq_iff_eq] at hnet_i
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · rcases hnet with rfl | ⟨y, hy, rfl⟩
          · refine ⟨a, ?_, rfl⟩
            simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
            exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
            by_cases hij : i = j
            · subst hij
              refine ⟨a, ?_, hnet_i.1.symm⟩
              simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
              exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
            · refine ⟨acc[j], ?_, rfl⟩
              simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
              refine Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩
              simp [Array.getElem_set, hij]
        · rcases hnet with rfl | hnet
          · exact ⟨acc[i], Array.getElem_mem hlt, hnet_i.1⟩
          · exact hnet
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (step _ (Or.inl rfl)))
      · exact ih _ (Or.inl h)
    · obtain ⟨y, hy, hyn⟩ := h
      exact ih _ (Or.inr (step _ (Or.inr ⟨y, hy, hyn⟩)))


/-- The main RIB of an update has a route for the network of each routing base route. -/
theorem main_of_base {main base s g o i f : Array Route}
    (_ : main = mainRib (base ++ s ++ g ++ o ++ i ++ f)) {c : Route} (hc : c ∈ base)
    (hnr : c.nonRouting = false) :
    ∃ y ∈ mainRib (base ++ s ++ g ++ o ++ i ++ f), y.network = c.network :=
  mainRib_nonempty ⟨c, by simp [hc], rfl, hnr⟩


/-- A route that a router's redistribution gives from its old main RIB leaves a candidate for
its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {x z : Route}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) (hx : x ∈ old.main)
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
    have hnm' := hnm
    unfold bgpOrigination at hnm'
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_network (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hyn]

end FatTree.Guarded.K20.Trial
