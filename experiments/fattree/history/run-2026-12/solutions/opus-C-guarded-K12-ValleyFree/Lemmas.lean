import LeanBatfishLib

/-!
# Lemmas about one router's update

What the proof needs beyond the library: a route with the best possible distance is in the main
RIB; `localBest` keeps a route of every prefix it is offered; a locally originated route is
sent when the configuration exports from the BGP RIB; redistributed routes are candidates.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model Std.WP

/-- A routing route of distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (hk : Rib.mainPreference s = (0, 0)) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  rw [hk]
  simp [Rib.morePreferred]

/-- A triple's condition on errors can be weakened to `True`. -/
theorem triple_err_true {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) : Triple x True Q (fun _ => True) := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => Triple.iff.mp ht trivial
  | error m => exact Triple.iff.mpr fun _ => trivial

/-- A fold that keeps the prefixes of its routes and adds the prefix of each element. -/
theorem foldl_net {α : Type} (f : Array Route → α → Array Route) (net : α → Prefix)
    (hkeep : ∀ acc a q, (∃ y ∈ acc, y.network = q) → ∃ y ∈ f acc a, y.network = q)
    (hnew : ∀ acc a, ∃ y ∈ f acc a, y.network = net a) :
    ∀ (l : List α) (init : Array Route),
      (∀ q, (∃ y ∈ init, y.network = q) → ∃ y ∈ l.foldl f init, y.network = q) ∧
      ∀ a ∈ l, ∃ y ∈ l.foldl f init, y.network = net a := by
  intro l
  induction l with
  | nil => intro init; exact ⟨fun q h => h, by simp⟩
  | cons a as ih =>
    intro init
    obtain ⟨h1, h2⟩ := ih (f init a)
    refine ⟨fun q hq => h1 q (hkeep init a q hq), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1 _ (hnew init b)
    · exact h2 b hb

/-- `localBest` keeps a route of every prefix it is offered. -/
theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_net _ Route.network ?_ ?_ rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
  · intro acc r q ⟨y, hy, hyq⟩
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyq⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, ?_⟩
          · rw [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at hp
            rw [← hyq, hp.1]
        · refine ⟨acc[j], ?_, hyq⟩
          rw [Array.set!_eq_setIfInBounds]
          exact Array.mem_iff_getElem.mpr ⟨j, by simp [hj], Array.getElem_setIfInBounds_ne hj hij⟩
      · exact ⟨y, hy, hyq⟩
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · refine ⟨r, ?_, rfl⟩
        rw [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
      · have : acc[i]! = acc[i] := by simp [hlt]
        exact ⟨acc[i], Array.getElem_mem hlt, hp.1⟩


/-- A router sends, over a session without add-path, the export of each best path that is
active in its main RIB, or that it originated when it exports from its BGP RIB. -/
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
    · rcases hact with h | ⟨h1, h2⟩
      · simp [h, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A route redistributed from the old main RIB gives a candidate of its prefix. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hname : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hname
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hz' : z ∈ zs := collect_mem hzs' (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[z])
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hmem hzs hz'
  obtain ⟨y, hy, hyn⟩ := localBest_net (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hyn]

end FatTree.Guarded.K12.Trial
