import experiments.fattree.runs.trial.Inv

/-!
# Candidates of a BGP RIB

`localBest` keeps a route for each network it is given (`localBest_cover`), so a route a router
originates gives a candidate for its network (`cands_of_originated`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model

/-- A step that keeps a route of each network it had, and one of the new route's network. -/
def Covers (f : Array Route → Route → Array Route) : Prop :=
  ∀ acc r, (∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network) ∧
    ∃ y' ∈ f acc r, y'.network = r.network

theorem foldl_cover {f : Array Route → Route → Array Route} (hf : Covers f) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ y ∈ acc, ∃ y' ∈ l.foldl f acc, y'.network = y.network) ∧
      ∀ x ∈ l, ∃ y' ∈ l.foldl f acc, y'.network = x.network
  | [], acc => ⟨fun y hy => ⟨y, hy, rfl⟩, fun x hx => by cases hx⟩
  | r :: l, acc => by
    obtain ⟨ih1, ih2⟩ := foldl_cover hf l (f acc r)
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨y1, hy1, he1⟩ := (hf acc r).1 y hy
      obtain ⟨y2, hy2, he2⟩ := ih1 y1 hy1
      exact ⟨y2, hy2, he2.trans he1⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y1, hy1, he1⟩ := (hf acc x).2
        obtain ⟨y2, hy2, he2⟩ := ih1 y1 hy1
        exact ⟨y2, hy2, he2.trans he1⟩
      · exact ih2 x hx

theorem localBest_cover (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_cover ?_ rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
  intro acc r
  dsimp only
  split
  · refine ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
    split
    · refine ⟨fun y hy => ?_, ⟨r, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hij : i = j
        · subst hij
          exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simp [Array.set!, hlt],
            by simp [Array.set!, Array.getElem_setIfInBounds]⟩, hpi.1.symm⟩
        · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simp [Array.set!, hj], ?_⟩, rfl⟩
          simp only [Array.set!]; rw [Array.getElem_setIfInBounds hj, if_neg hij]
      · exact Array.mem_iff_getElem.mpr ⟨i, by simp [Array.set!, hlt],
          by simp [Array.set!, Array.getElem_setIfInBounds]⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

/-- A route that a router originates from its old main RIB gives a candidate for its network. -/
theorem cands_of_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x z : Route} (hx : x ∈ old.main)
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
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
    simp only [] at hzs
    rw [hpol] at hzs
    simp only [] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_cover p hzo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, hyn]

/-- A router sends, over a session without add-path, the export of each best path it
originated, when it exports BGP routes from its BGP RIB (as Cisco routers do), active in its main
RIB or not. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hrib : k.config.exportBgpFromBgpRib = true) (hself : r.bgp.map (·.receivedFrom) = some .self)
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
    · simp [hrib, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at h
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

end FatTree.Plain.K20.Sol
