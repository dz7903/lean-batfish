import LeanBatfishLib

/-!
# Facts about one router's update used by the liveness proof
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- A routing route of distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp [Array.all_eq_true', Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s || (Rib.ofRoutes ks.main).isActive r) = true)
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
    · simp only [he, bind, Except.bind, pure, Except.pure]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkeep
      rw [if_pos (by simpa using hkeep)]
      rfl
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem foldl_nets {α : Type} (f : Array Route → α → Array Route) (g : α → Prefix)
    (hf : ∀ acc a q, (q ∈ acc.toList.map (·.network) ∨ q = g a) →
      q ∈ (f acc a).toList.map (·.network)) :
    ∀ (l : List α) (acc : Array Route) q, (q ∈ acc.toList.map (·.network) ∨ ∃ a ∈ l, q = g a) →
      q ∈ (l.foldl f acc).toList.map (·.network)
  | [], acc, q, h => by simpa using h
  | a :: as, acc, q, h => by
    simp only [List.foldl_cons]
    apply foldl_nets f g hf as
    rcases h with h | ⟨b, hb, rfl⟩
    · exact Or.inl (hf acc a _ (Or.inl h))
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (hf acc b _ (Or.inr rfl))
      · exact Or.inr ⟨b, hb, rfl⟩

theorem foldl_nets' {α : Type} (f : Array Route → α → Array Route) (g : α → Prefix)
    (hf : ∀ acc a q, (q ∈ acc.toList.map (·.network) ∨ q = g a) →
      q ∈ (f acc a).toList.map (·.network)) (l : List α) (q : Prefix) (h : ∃ a ∈ l, q = g a) :
    ∃ y ∈ l.foldl f #[], y.network = q := by
  obtain ⟨y, hy, hyn⟩ := List.mem_map.mp (foldl_nets f g hf l #[] q (Or.inr h))
  exact ⟨y, Array.mem_toList_iff.mp hy, hyn⟩

/-- Locally originated routes keep a route for each of their networks. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_nets' _ (fun r : Route => r.network) ?_ rs.toList x.network
    ⟨x, Array.mem_toList_iff.mpr hx, rfl⟩
  intro acc a q hq
  dsimp only
  split
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton]
    rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr hq
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    have hq' : q ∈ acc.toList.map (·.network) := by
      rcases hq with hq | rfl
      · exact hq
      · rw [← hnet]; exact List.mem_map_of_mem (Array.mem_toList_iff.mpr (Array.getElem_mem _))
    split
    · have hmap : (acc.set! i a).toList.map (·.network) = acc.toList.map (·.network) := by
        apply List.ext_getElem
        · simp
        · intro m h1 h2
          simp only [List.getElem_map, Array.getElem_toList, Array.set!_eq_setIfInBounds]
          rw [Array.getElem_setIfInBounds]
          split
          · subst_vars; exact hnet.symm
          · rfl
      rw [hmap]; exact hq'
    · exact hq'

/-- A route the router originates from its main RIB gives a candidate for its network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x y : Route} (hx : x ∈ old.main)
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hyo : y ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    exact collect_mem hzs' (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y'', hy'', hn''⟩ := localBest_network p hyo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy'') :
      y'' ∈ localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
        match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hn'']

end LeanBatfish.Model
