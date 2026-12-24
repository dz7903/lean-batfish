import LeanBatfishLib

/-!
# Facts about one router's update, for the liveness proof

* `exports_mem_adv`: over a session that advertises inactive routes, a router sends the export
  of each of its best paths;
* `exports_mem_main`: a router that does not export from its BGP RIB only sends the export of
  each non-BGP route of its main RIB;
* `localBest_network`: the locally originated routes keep a route for each network.
-/

namespace LeanBatfish.Model

open Reasoning Policy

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

theorem exports_mem_main {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hcfg : k.config.exportBgpFromBgpRib = false) {r : Route}
    (hr : r ∈ ks.main) (hnb : r.isBgpRoute = false) {e : Route}
    (he : Bgp.exportMainRibRoute k.config s r (fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?) = .ok (some e)) : e ∈ xs := by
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
    simp only [hcfg] at hpairs
    obtain ⟨fromMain, hmain, hpairs⟩ := bind_ok hpairs
    simp only [pure, Except.pure, Except.ok.injEq] at hpairs
    subst hpairs
    refine Array.mem_append_right _ ?_
    refine collect_mem hmain (x := r) (zs := #[(r, e)]) (Array.mem_toList_iff.mpr hr) ?_ (by simp)
    simp only [hnb]
    simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem mem_set!_self {acc : Array Route} {i : Nat} (h : i < acc.size) (r : Route) :
    r ∈ acc.set! i r := by
  simp only [Array.set!]
  rw [Array.mem_iff_getElem]
  exact ⟨i, by simpa using h, by simp⟩

theorem mem_set!_other {acc : Array Route} {i j : Nat} (h : j < acc.size) (r : Route)
    (hij : i ≠ j) : acc[j] ∈ acc.set! i r := by
  simp only [Array.set!]
  rw [Array.mem_iff_getElem]
  refine ⟨j, by simpa using h, ?_⟩
  rw [Array.getElem_setIfInBounds]
  simp [hij]
  exact h

/-- The step of `localBest`. -/
abbrev localStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localStep_keeps (p : BgpProcess) (acc : Array Route) (r : Route) :
    (∀ z ∈ acc, ∃ z' ∈ localStep p acc r, z'.network = z.network) ∧
      ∃ z' ∈ localStep p acc r, z'.network = r.network := by
  unfold localStep
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hnet, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hnet
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · refine ⟨fun z hz => ?_, ⟨r, mem_set!_self hlt r, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
      by_cases hij : i = j
      · subst hij; exact ⟨r, mem_set!_self hlt r, hnet.1.symm⟩
      · exact ⟨acc[j], mem_set!_other hj r hij, rfl⟩
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hnet.1⟩⟩

theorem localBest_network (p : BgpProcess) {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  have hfold : localBest p rs = rs.foldl (localStep p) #[] := rfl
  rw [hfold, ← Array.foldl_toList]
  have hy := Array.mem_toList_iff.mpr hy
  generalize rs.toList = l at hy
  suffices ∀ (l : List Route) (acc : Array Route), (y ∈ l ∨ ∃ z ∈ acc, z.network = y.network) →
      ∃ z ∈ l.foldl (localStep p) acc, z.network = y.network from this l #[] (Or.inl hy)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨z, hz, hzy⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (localStep_keeps p acc y).2
      · exact Or.inl h
    · obtain ⟨z', hz', hn⟩ := (localStep_keeps p acc a).1 z hz
      exact Or.inr ⟨z', hz', hn.trans hzy⟩


/-- A route a router redistributes from its main RIB leaves a candidate for its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hpol : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hfind : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hpol' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := hpol
    obtain ⟨zs, hzs⟩ := collect_each horig hpol'
    refine collect_mem horig hpol' hzs ?_
    simp only [hfind] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z, hz, hzn⟩ := localBest_network p hyo
  obtain ⟨w, hw, hwk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hz) :
      z ∈ localBest p originated ++ _ ++ _)
  refine ⟨w, hw, ?_⟩
  have : w.network = z.network := congrArg Prod.fst hwk
  rw [this, hzn]

/-- Every route of a main RIB is a routing route. -/
theorem mainRib_routing {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hy)).1
  simpa using (Array.mem_filter.mp this).2

end LeanBatfish.Model
