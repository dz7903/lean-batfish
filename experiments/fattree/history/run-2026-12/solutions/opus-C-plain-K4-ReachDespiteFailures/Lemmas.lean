import LeanBatfishLib

/-!
# Generic lemmas about one router's update
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem setIf_mem {acc : Array Route} {i : Nat} {a : Route} (h : i < acc.size) :
    a ∈ acc.setIfInBounds i a := by
  have : (acc.setIfInBounds i a)[i]'(by simpa using h) = a := by simp
  have h2 := Array.getElem_mem (xs := acc.setIfInBounds i a) (i := i) (by simpa using h)
  rwa [this] at h2

/-- `localBest` keeps a route of every network it is given one of. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    -- After the step, the accumulator covers `x` if `x = a` or the old one did.
    -- After the step, the accumulator covers `x` if `x = a` or the old one did.
    have step : ∀ z, (z = a ∨ ∃ y ∈ acc, y.network = z.network) →
        ∃ y ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned ==
              (a.bgp.map BgpAttrs.originMechanism).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
              then acc.set! i a else acc), y.network = z.network := by
      intro z hz
      split
      · rcases hz with rfl | ⟨y, hy, hyz⟩
        · exact ⟨z, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, hyz⟩
      · rename_i i hi
        have hiv := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hai, _⟩ := hiv
        simp only [Bool.and_eq_true, beq_iff_eq] at hai
        split
        · -- `acc[i]` is replaced by `a`, of the same network.
          rcases hz with rfl | ⟨y, hy, hyz⟩
          · refine ⟨z, ?_, rfl⟩
            simp only [Array.set!_eq_setIfInBounds]
            exact setIf_mem hlt
          · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
            by_cases hji : j = i
            · subst hji
              refine ⟨a, ?_, hai.1.symm ▸ hyz⟩
              simp only [Array.set!_eq_setIfInBounds]
              exact setIf_mem hlt
            · refine ⟨acc[j], ?_, hyz⟩
              simp only [Array.set!_eq_setIfInBounds]
              have : (acc.setIfInBounds i a)[j]'(by simpa using hj) = acc[j] := by
                rw [Array.getElem_setIfInBounds_ne]; exact Ne.symm hji
              rw [← this]; exact Array.getElem_mem _
        · rcases hz with rfl | hz
          · exact ⟨acc[i], Array.getElem_mem _, hai.1⟩
          · exact hz
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (step x (Or.inl rfl)))
      · exact ih _ (Or.inl h)
    · exact ih _ (Or.inr (step x (Or.inr h)))

/-- A route a router redistributes from its old main RIB gives a candidate of its BGP RIB for the
same network. -/
theorem originated_mem {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]))
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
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
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    refine collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx) ?_ (by simp)
    simp [hz, bind, Except.bind, pure, Except.pure]
  obtain ⟨y, hy, hyn⟩ := localBest_nonempty (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hyn]

end FatTree.Plain.K4.Sol
