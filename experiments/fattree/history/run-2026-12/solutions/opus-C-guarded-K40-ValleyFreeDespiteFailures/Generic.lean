import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Facts about one router's update, for any network

What a router's update gives, used by the CB-graph's roots and edges: the shape of the new state
(`step_shape`), that a router resolves the addresses of its neighbors once its main RIB holds
its connected routes (`resolvable_of_base`), and that a candidate for the destination makes the
BGP RIB select a route for it (`selects_of_cand`).
-/

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy Std.WP

/-- The shape of a router's new state: its best paths are the selection among the BGP candidates,
and its main RIB is the best of its base routes, other routes and its BGP RIB's exposed routes. -/
theorem step_shape {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p)
    (hospf : r.ospf = none) (hisis : r.isis = none) :
    ∃ cands, r.bgpCandidates net p X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok cands ∧
      st.bgp = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands).1 ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands).2 ∧
      ∃ stat gens, (∀ y ∈ stat, y ∈ r.conditionalStatics) ∧
        (∀ y ∈ gens, ∃ g ∈ r.vrf.generatedRoutes, y.network = g.network) ∧
        st.main = mainRib (r.base ++ stat ++ gens ++ #[] ++ #[] ++
          (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting)) := by
  unfold Router.step at h
  obtain ⟨⟨oi, oe, e1, e2, om⟩, hospfStep, h⟩ := bind_ok h
  simp only [Router.ospfStep, hospf, pure, Except.pure, Except.ok.injEq] at hospfStep
  simp only [] at h
  obtain ⟨⟨i1, i2, im⟩, hisisStep, h⟩ := bind_ok h
  simp only [Router.isisStep, hisis, pure, Except.pure, Except.ok.injEq] at hisisStep
  simp only [] at h
  obtain ⟨⟨kept, best⟩, hbgpStep, h⟩ := bind_ok h
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  simp only [] at h
  obtain ⟨stat, hstat, h⟩ := bind_ok h
  obtain ⟨gens, hgens, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  cases hospfStep
  cases hisisStep
  have h1 : kept = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands).1 := by
    rw [← hsel]
  have h2 : best = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands).2 := by
    rw [← hsel]
  refine ⟨cands, hc, h1, h2, stat, gens, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, zs, hzs, hy⟩ := mem_collect hstat hy
    have : y = x := by
      simp only [] at hzs
      split at hzs
      · obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
      all_goals
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
    subst this
    exact Array.mem_toList_iff.mp hx
  · intro y hy
    unfold Router.generated at hgens
    split at hgens
    · simp [pure, Except.pure] at hgens; subst hgens; simp at hy
    · obtain ⟨g, hgm, zs, hzs, hy⟩ := mem_collect hgens hy
      exact ⟨g, Array.mem_toList_iff.mp hgm, activate_network (mem_ret_toArray hzs hy)⟩
  · simp [hp]

/-- A router's main RIB, after an update, resolves the address of every neighbor that a base
route of the router covers. -/
theorem resolvable_of_base {rs : Array Route} {y : Route} (hy : y ∈ rs) (hnr : y.nonRouting = false)
    (hfwd : Every Fwd (mainRib rs)) {ip : Ip} (hnet : y.network = Prefix.make ip ⟨31, by decide⟩) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  obtain ⟨y', hy', hn'⟩ := mainRib_nonempty ⟨y, hy, rfl, hnr⟩
  exact resolvable_mainRib hy' (hfwd y' hy') (by decide) (hn'.trans hnet)

/-- What a router sends over a session without add-path: the export of each best path it keeps
(`exports_mem`, for any reason the router keeps the path, such as having originated it). -/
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
      split
      · rfl
      · simp_all
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- **A link delivers a candidate**: if neighbor `k` keeps a best path `y` for export, and the
transfer of `y` over the link delivers a route whose next hop the router resolves, the router
has a candidate for `y`'s network. -/
theorem cand_of_link {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (hc : r.bgpCandidates net p X old oldMain input = .ok cands) {l : BgpLink} (hl : l ∈ r.bgpLinks)
    {k : Router} (hk : net[l.sender]? = some k) {pk : BgpProcess} (hkp : k.bgp = some pk)
    (hap : l.session.reverse.additionalPaths = false) {y : Route} (hy : y ∈ (X l.sender).bgpBest)
    (hkeep : (l.session.reverse.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (y.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable y pk.clientToClientReflection l.session.reverse ||
      (Rib.ofRoutes (X l.sender).main).isActive y) = true)
    (hres : Bgp.resolvable oldMain l.session.remoteIp = true)
    (ht : Triple (LeanBatfish.Smt.transfer k.config r.config l.session y) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip l.session.remoteIp) (fun _ => False)) :
    ∃ c ∈ cands, c.network = y.network := by
  obtain ⟨e, he, z, hz, hnh⟩ := LeanBatfish.Smt.through_of_triple ht
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hex := exports_mem' hxs hkp hap hy hkeep he
  have hres' : resolvedIn oldMain z = true := by
    unfold resolvedIn; rw [hnh]; simp [hres]
  obtain ⟨c, hc', hsrc⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e hex z hz hres'
  refine ⟨c, hc', ?_⟩
  have h1 : c.network = z.network := congrArg Prod.fst hsrc
  rw [h1, (importRoute_network hz).1, (exportRoute_network he).1]

/-- **A candidate makes a selection**: if the router has a candidate for `dst`, its new state
selects a best path for `dst` that is active in its main RIB, when the BGP RIB selects only
routing BGP routes for `dst`, nothing else of the main RIB is for `dst`, and multipath is off. -/
theorem sel_of_cand {r : Router} {p : BgpProcess} {main : Rib} {old : Array Route}
    {cands : Array Route} {st : RouterState} {dst : Prefix}
    (hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) main old cands).2)
    {stat gens : Array Route}
    (hmain : st.main = mainRib (r.base ++ stat ++ gens ++ #[] ++ #[] ++
      (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting)))
    (hmp : (Bgp.ribSettings p).multipath = false)
    (hother : ∀ y ∈ r.base ++ stat ++ gens, y.network ≠ dst)
    (hP : ∀ y ∈ st.bgpBest, y.network = dst → y.bgp.isSome = true ∧ y.nonRouting = false)
    {c : Route} (hc : c ∈ cands) (hcn : c.network = dst) :
    ∃ y ∈ st.bgpBest, y.network = dst ∧ y.bgp.isSome = true ∧
      (Rib.ofRoutes st.main).isActive y = true := by
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := main) (old := old) hc
  rw [← hbest, hcn] at *
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hexp] at hmain
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := r.base ++ stat ++ gens ++ #[] ++ #[] ++
      st.bgpBest.filter (!·.nonRouting)) (p := dst)
    ⟨b, by simp [hb, (hP b hb hbn).2], hbn, (hP b hb hbn).2⟩
  have hyL := mem_mainRib hy
  have hyb : y ∈ st.bgpBest := by
    simp only [Array.mem_append, Array.mem_filter] at hyL
    rcases hyL with ((((h | h) | h) | h) | h) | h
    · exact absurd hyn (hother y (by simp [h]))
    · exact absurd hyn (hother y (by simp [h]))
    · exact absurd hyn (hother y (by simp [h]))
    · simp at h
    · simp at h
    · exact h.1
  refine ⟨y, hyb, hyn, (hP y hyb hyn).1, ?_⟩
  rw [hmain]
  exact isActive_mainRib hy

/-- The networks of `localBest`'s step: setting an entry to a route of the same network. -/
theorem map_network_set {acc : Array Route} {i : Nat} {r : Route}
    (h : ∀ hi : i < acc.size, acc[i].network = r.network) :
    (acc.set! i r).map (·.network) = acc.map (·.network) := by
  apply Array.ext'
  simp only [Array.toList_map, Array.set!, Array.toList_setIfInBounds, List.map_set]
  by_cases hi : i < acc.size
  · have := h hi
    rw [← this]
    apply List.ext_getElem (by simp)
    intro n h1 h2
    rw [List.getElem_set]
    split
    · subst_vars; simp
    · rfl
  · rw [List.set_eq_of_length_le (by rw [List.length_map, Array.length_toList]; omega)]

/-- **Locally originated routes**: `localBest` keeps a route for every network it is offered one
for. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  suffices h : ∀ (l : List Route) (acc : Array Route),
      x.network ∈ acc.map (·.network) ∨ x ∈ l →
      x.network ∈ (l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc).map
          (·.network) by
    have := h rs.toList #[] (Or.inr (Array.mem_toList_iff.mpr hx))
    unfold localBest
    rw [← Array.foldl_toList]
    obtain ⟨y, hy, hyn⟩ := Array.mem_map.mp this
    exact ⟨y, hy, hyn⟩
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · exact h
    · cases h
  | cons r l ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · left
      split
      · simp only [Array.map_push, Array.mem_push]; exact Or.inl h
      · rename_i i hi
        split
        · rw [map_network_set]
          · exact h
          · intro hi'
            have := Array.findIdx?_eq_some_iff_getElem.mp hi
            obtain ⟨hlt, hp, _⟩ := this
            simp only [Bool.and_eq_true, beq_iff_eq] at hp
            exact hp.1
        · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        split
        · simp
        · rename_i i hi
          have := Array.findIdx?_eq_some_iff_getElem.mp hi
          obtain ⟨hlt, hp, _⟩ := this
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          split
          · rw [map_network_set]
            · exact Array.mem_map.mpr ⟨_, Array.getElem_mem hlt, hp.1⟩
            · intro _; exact hp.1
          · exact Array.mem_map.mpr ⟨_, Array.getElem_mem hlt, hp.1⟩
      · exact Or.inr h

/-- **An originated route is a candidate**: if a redistribution policy of the router turns a
route of its old main RIB into `z`, the router has a candidate for `z`'s network. -/
theorem cand_of_origin {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (hc : r.bgpCandidates net p X old oldMain input = .ok cands) {name : Option String}
    {mech : OriginMechanism} (hm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x z : Route} (hx : x ∈ old.main)
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  have hzo : z ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech)) hm
    refine collect_mem horig hm hzs ?_
    simp only [] at hzs
    rw [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_nonempty (p := p) hzo
  obtain ⟨c, hc, hsrc⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  exact ⟨c, hc, (congrArg Prod.fst hsrc).trans hyn⟩

end VF40
