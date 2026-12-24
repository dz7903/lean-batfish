import LeanBatfishLib

/-!
# Facts about one router's update, for liveness

* a route of distance and metric 0 offered to the main RIB enters it (`mem_mainRib_of_zero`);
* a router sends the export of each best path it keeps for export (`exports_mem'`, a variant of
  `exports_mem` that also covers routes the router originated);
* the routes a router originates by redistribution reach its BGP candidates
  (`bgpCandidates_originated`).
-/

namespace LeanBatfish.Model

open Reasoning Policy

theorem mem_bestBy_of_zero {key : Route → Nat × Nat} {rs : Array Route} {s : Route}
    (hs : s ∈ rs) (hk : key s = (0, 0)) : s ∈ LeanBatfish.bestBy key rs := by
  unfold LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨hs, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [hk, Rib.morePreferred]

theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib
  exact mem_bestBy_of_zero (Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩)
    (by simp [Rib.mainPreference, ha, hm])

/-- The condition under which a router keeps a best path for export, whatever the session. -/
def keepsForExport (c : Configuration) (main : Array Route) (r : Route) : Bool :=
  (c.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes main).isActive r

/-- A router sends, over a session without add-path, the export of each best path it keeps for
export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : keepsForExport k.config ks.main r = true) {e : Route}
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
        simp only [keepsForExport, Bool.or_eq_true] at hkeep
        simp only [Bool.or_eq_true]
        rcases hkeep with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      simp [hk, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end LeanBatfish.Model

namespace LeanBatfish.Model

open Reasoning Policy

/-- Setting an element in bounds keeps a route of each network, when the new element has the
network of the old one. -/
theorem set_network {acc : Array Route} {i : Nat} (hi : i < acc.size) {a : Route}
    (hai : acc[i].network = a.network) {y : Route} (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i a, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨a, by simpa using Array.mem_setIfInBounds (a := a) hi, hai.symm⟩
  · refine ⟨acc[j], ?_, rfl⟩
    rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
    exact ⟨j, by simpa using hj, by rw [Array.getElem_setIfInBounds hj, if_neg hij]⟩

/-- A fold whose steps keep a route of each network, and add one of the new route's network,
keeps a route of each network it is given. -/
theorem foldl_network {f : Array Route → Route → Array Route}
    (hf : ∀ acc a, (∀ z ∈ acc, ∃ y' ∈ f acc a, y'.network = z.network) ∧
      ∃ y' ∈ f acc a, y'.network = a.network) :
    ∀ (l : List Route) (acc : Array Route) (y : Route),
      (y ∈ l ∨ ∃ y' ∈ acc, y'.network = y.network) →
      ∃ y' ∈ l.foldl f acc, y'.network = y.network := by
  intro l
  induction l with
  | nil => intro acc y h; simpa using h
  | cons a as ih =>
    intro acc y h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y', hy', hyn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc y).2
      · exact Or.inl h
    · obtain ⟨y'', hy'', h''⟩ := (hf acc a).1 y' hy'
      exact Or.inr ⟨y'', hy'', h''.trans hyn⟩

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ y' ∈ localBest p rs, y'.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_network (fun acc a => ?_) _ _ _ (Or.inl (Array.mem_toList_iff.mpr hy))
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨a, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    split
    · refine ⟨fun z hz => set_network hlt hnet hz, a, ?_, rfl⟩
      simpa using Array.mem_setIfInBounds (a := a) hlt
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, acc[i], Array.getElem_mem hlt, hnet⟩

/-- **Originated routes reach the candidates**: a route the router originates by redistribution
from its main RIB gives a candidate for the same network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := hm
  obtain ⟨zs, hzs⟩ := collect_each horig hm'
  have hyo : y ∈ originated := by
    refine collect_mem horig hm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network (p := p) hyo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  exact ⟨y2, hy2, (congrArg Prod.fst hy2k).trans hy1n⟩

end LeanBatfish.Model
