import LeanBatfishLib

/-!
# Generic facts used by the proof

* `exports_mem'`: `exports_mem` for a best path kept for export because the router originated
  it (`exportBgpFromBgpRib`) or because it is active.
* `bgpBest_unique`: the BGP RIB has one best path per prefix.
* `mainRib_nonRouting`: the main RIB holds routing routes only.
* `localBest_network`, `bgpCandidates_originated`: a route the router originates leaves a
  candidate with its source.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- A router sends, over a session without add-path, the export of each best path it keeps
for export: one it originated (Cisco-style) or one active in its main RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self) ∨
      (Rib.ofRoutes ks.main).isActive r = true)
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hk : (s.advertiseInactive || (k.config.exportBgpFromBgpRib &&
      (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true := by
    rcases hkeep with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · simp [h]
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
    · simp only [hk, ite_true, he, bind, Except.bind, pure, Except.pure, Option.map_some,
        Option.toArray_some]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl
/-- The BGP RIB has at most one best path per prefix. -/
theorem bgpBest_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2)
    (hy : y ∈ (selectBgp st main old cands).2) (hxy : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  have hyq := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have : p = q := hxp.symm.trans (hxy.trans hyq)
  subst this
  rw [hp] at hq
  exact Option.some.inj hq

/-- The main RIB holds routing routes only. -/
theorem mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hy)).1
  simpa using (Array.mem_filter.mp this).2

/-- A fold whose steps keep a route of each network and add one for the element's keeps a route
of each network it saw. -/
theorem foldl_networks {f : Array Route → Route → Array Route}
    (hf : ∀ acc a, (∀ z ∈ acc, ∃ y ∈ f acc a, y.network = z.network) ∧
      ∃ y ∈ f acc a, y.network = a.network) {x : Route} :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right; exact (hf acc x).2
      · left; exact h
    · right
      obtain ⟨y', hy', hy'y⟩ := (hf acc a).1 y hy
      exact ⟨y', hy', hy'y.trans hyx⟩

/-- `localBest` keeps a route for the network of each route. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_networks (fun acc a => ?_) _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨a, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hilt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      exact hpi.1
    split
    · have step : ∀ z ∈ acc, ∃ y ∈ acc.set! i a, y.network = z.network := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        by_cases hij : i = j
        · subst hij
          refine ⟨a, ?_, hnet.symm⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_setIfInBounds hilt
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.mem_iff_getElem]
          refine ⟨j, by simpa using hj, ?_⟩
          rw [Array.getElem_setIfInBounds hj]; simp [hij]
      refine ⟨step, ?_⟩
      obtain ⟨y, hy, hyn⟩ := step acc[i] (Array.getElem_mem hilt)
      exact ⟨y, hy, hyn.trans hnet⟩
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨acc[i], Array.getElem_mem hilt, hnet⟩⟩

/-- A route the router originates from its main RIB leaves a candidate with the source of an
originated route for the same network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y2 ∈ cands, ∃ y1, sourceKey y2 = sourceKey y1 ∧ y1.network = y.network ∧
      ∃ nm ∈ bgpOrigination r.config p, ∃ pol', nm.1.bind r.config.routingPolicies.find? = some pol' ∧
        ∃ x' ∈ old.main, Bgp.redistribute r.config p pol' nm.2 x' = .ok (some y1) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hyo : y ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network (p := p) hyo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, y1, hy2k, hy1n, ?_⟩
  obtain ⟨nm, hnm2, ws, hws, hy1w⟩ := mem_collect horig (mem_localBest hy1)
  refine ⟨nm, hnm2, ?_⟩
  obtain ⟨nm1, nm2⟩ := nm
  simp only [] at hws
  split at hws
  · simp [pure, Except.pure] at hws; subst hws; simp at hy1w
  · rename_i pol' hpol'
    obtain ⟨x', hx', us, hus, hy1u⟩ := mem_collect hws hy1w
    exact ⟨pol', hpol', x', Array.mem_toList_iff.mp hx', mem_ret_toArray hus hy1u⟩

/-- `received_fits` from what `exports_inBlock` needs: the sender's best paths and main-RIB
routes fit `Uk`. -/
theorem received_fits' {block : Prefix → Bool} {U Uk : Array Route} {k : Router} {ks : RouterState}
    {s : Bgp.Session} {c : Configuration} {s' : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hbest : Every (Fits block Uk) ks.bgpBest)
    (hmainU : Every (Fits block Uk) ks.main)
    (hadd : s.additionalPaths = false)
    (hgen : ∀ g ∈ s.localEnd.peer.generatedRoutes, outsideB block g.network = true)
    (hU : inU block Uk (sendFitsB block U k s c s') = true)
    {y z : Route} (hy : y ∈ ys) (hz : Bgp.importRoute c s' y = .ok (some z)) : Fits block U z := by
  intro hzin
  have hzy : z.network = y.network := (importRoute_network hz).1
  have hyin : InBlock block y := by show block y.network = true; rw [← hzy]; exact hzin
  obtain ⟨x, hxU, hxin, he⟩ := exports_inBlock h hbest hmainU hadd hgen hy hyin
  have ht := of_inU hU hxU hxin
  simp only [sendFitsB, Bool.and_eq_true, Bool.or_eq_true] at ht
  rcases he with he | ⟨hb, he⟩
  · rw [he] at ht
    exact fits_of_fitsOpt (by simpa using ht.1) hz hzin
  · rcases ht.2 with hb' | ht2
    · rw [hb] at hb'; cases hb'
    · rw [he] at ht2
      exact fits_of_fitsOpt (by simpa using ht2) hz hzin

end LeanBatfish.Model
