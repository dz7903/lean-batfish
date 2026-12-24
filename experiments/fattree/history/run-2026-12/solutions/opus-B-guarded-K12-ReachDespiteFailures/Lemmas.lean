import LeanBatfishLib

/-!
# Lemmas about one router's update, for the CB-graph of the fat tree
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy

/-- A router sends, over a session that advertises inactive routes and has no add-path, the
export of each of its best paths. -/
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

theorem localBest_step {p : BgpProcess} (acc : Array Route) (r : Route) (N : Prefix) :
    let f := fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    ((∃ c ∈ acc, c.network = N) ∨ r.network = N) → ∃ c ∈ f acc r, c.network = N := by
  intro f h
  simp only [f]
  split
  · rcases h with ⟨c, hc, hn⟩ | h
    · exact ⟨c, Array.mem_push_of_mem _ hc, hn⟩
    · exact ⟨r, by simp, h⟩
  · rename_i i hi
    have hlt := Array.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨hlt, hpi, _⟩ := hlt
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · -- replaced
      by_cases hN : r.network = N
      · exact ⟨r, by simp [Array.set!, Array.mem_setIfInBounds, hlt], hN⟩
      · rcases h with ⟨c, hc, hn⟩ | h
        · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hc
          by_cases hji : j = i
          · subst hji; exact absurd (hpi.1.symm.trans hn) hN
          · refine ⟨acc[j], ?_, hn⟩
            rw [Array.mem_iff_getElem]
            refine ⟨j, by simp [Array.set!]; omega, ?_⟩
            simp only [Array.set!]; rw [Array.getElem_setIfInBounds_ne (h := Ne.symm hji)]
        · exact absurd h hN
    · rcases h with h | h
      · exact h
      · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1.trans h⟩

/-- `localBest` keeps a route of the network of each route it is given. -/
theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ c ∈ localBest p rs, c.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ c ∈ acc, c.network = x.network) →
      ∃ c ∈ l.foldl (fun acc r =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        c.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (localBest_step (p := p) acc x x.network (Or.inr rfl))
      · exact Or.inl h
    · exact Or.inr (localBest_step (p := p) acc a x.network (Or.inl h))

/-- **The candidates include what the router originates**: a route redistributed from its old
main RIB gives a candidate of the same network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hmem : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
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
    have hmem' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := by
      simpa [bgpOrigination] using hmem
    obtain ⟨zs, hzs⟩ := collect_each horig hmem'
    refine collect_mem horig hmem' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨c, hc, hcn⟩ := localBest_net (p := p) hyo
  obtain ⟨d, hd, hdk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hc) :
      c ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨d, hd, ?_⟩
  have := congrArg Prod.fst hdk
  simp only [sourceKey] at this
  rw [this, hcn]

end FatTree.Guarded.K12.Sol
