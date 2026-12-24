import LeanBatfishLib

/-!
# Facts about one router's update used by the proof of `reach`
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- With `exportBgpFromBgpRib`, no add-path and no route generated for the neighbor, every
route a router sends is the export of one of its best paths. -/
theorem exports_from_best {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hexp : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ ys) : ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupInto hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      have hq := Array.mem_toList_iff.mp hq
      unfold Router.exportPairs at hpairs
      try simp only [] at hpairs
      split at hpairs
      case h_2 => simp [pure, Except.pure] at hpairs; subst hpairs; simp at hq
      case h_1 p' _ =>
        obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
        have hp : pairs = fromRib := by
          simp only [hexp, if_true] at hpairs
          simp [bind, Except.bind, pure, Except.pure] at hpairs
          simp [hpairs]
        subst hp
        obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib hq
        split at hws
        · obtain ⟨o, ho, hws⟩ := bind_ok hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r'' =>
            have hq' : r = x ∧ r' = r'' := by simpa using hq
            have ho' : Bgp.exportRoute k.config s x = .ok (some y) := by rw [hyr, hq'.2]; exact ho
            have hx := Array.mem_toList_iff.mp hx
            rw [hadd] at hx
            exact ⟨x, hx, ho'⟩
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · rw [hgen] at hgens
      simp [Router.collect, pure, Except.pure] at hgens
      subst hgens; simp at hy

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for sending: one it originated, with `exportBgpFromBgpRib`, or one active in its main
RIB. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : ((k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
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
        simp only [Bool.or_eq_true] at hkeep ⊢
        rcases hkeep with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      simp only [hk, he, bind, Except.bind, pure, Except.pure, if_true, Option.map_some,
        Option.toArray_some]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The update of a router without OSPF, IS-IS, conditional statics, generated routes and
multipath: its main RIB is built from its base routes and its best paths, and its BGP RIB is
the selection among its candidates. -/
theorem step_shape {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) (hospf : r.ospf = none)
    (hisis : r.isis = none) (hstat : r.conditionalStatics = #[])
    (hgen : r.vrf.generatedRoutes = #[]) {p : BgpProcess} (hp : r.bgp = some p)
    (hmp : (Bgp.ribSettings p).multipath = false) :
    st.main = mainRib (r.base ++ st.bgpBest.filter (!·.nonRouting)) ∧
    ∃ cands, r.bgpCandidates net p X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok cands ∧
      (st.bgp, st.bgpBest) =
        selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospfStep, hisisStep, hbgp, hstat', hgens, _, _, hmain⟩ :=
    step_parts h
  simp only [Router.ospfStep, hospf, pure, Except.pure, Except.ok.injEq] at hospfStep
  simp only [Router.isisStep, hisis, pure, Except.pure, Except.ok.injEq] at hisisStep
  simp only [Router.activeStatics, hstat, Router.collect, pure, Except.pure, Except.ok.injEq,
    List.toList_toArray, Array.toList_empty] at hstat'
  simp only [Router.generated, hgen, Array.isEmpty_empty, if_true, pure, Except.pure,
    Except.ok.injEq] at hgens
  subst hospfStep hisisStep hstat' hgens
  refine ⟨?_, ?_⟩
  · rw [hmain, hp]
    simp [exposed, hmp]
  · obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
    exact ⟨cands, hc, heq⟩

/-- Locally originated routes keep, for each network originated, a route for it. -/
theorem localBest_network (p : BgpProcess) (rs : Array Route) {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have key : ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (init := acc) (fun acc r =>
        let mech := (r.bgp.map (fun b : BgpAttrs => b.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (fun b : BgpAttrs => b.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc),
        y.network = x.network := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons a as ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      -- After one step, a route of `acc` or `a` still has a route of its network.
      have hkeep : ∀ z, (z = a ∨ z ∈ acc) → ∃ y' ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (fun b : BgpAttrs => b.originMechanism)).getD .learned ==
              (a.bgp.map (fun b : BgpAttrs => b.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map (fun b : BgpAttrs => b.originMechanism)).getD .learned) a acc[i]!
              then acc.set! i a else acc), y'.network = z.network := by
        intro z hz
        split
        · rcases hz with rfl | hz
          · exact ⟨z, Array.mem_push_self, rfl⟩
          · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
        · rename_i i hi
          obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
          have hnet : acc[i].network = a.network := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
          split
          · rw [Array.set!_eq_setIfInBounds]
            rcases hz with rfl | hz
            · exact ⟨z, Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩, rfl⟩
            · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
              by_cases hij : i = j
              · subst hij
                exact ⟨a, Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩, hnet.symm⟩
              · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simp [hj], by
                  rw [Array.getElem_setIfInBounds (by simpa using hj)]; simp [hij]⟩, rfl⟩
          · rcases hz with rfl | hz
            · exact ⟨acc[i], Array.getElem_mem hlt, hnet⟩
            · exact ⟨z, hz, rfl⟩
      rcases h with h | ⟨y, hy, hyx⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (hkeep _ (Or.inl rfl))
        · exact Or.inl h
      · obtain ⟨y', hy', hn⟩ := hkeep y (Or.inr hy)
        exact Or.inr ⟨y', hy', hn.trans hyx⟩
  exact key _ #[] (Or.inl (Array.mem_toList_iff.mpr hx))

/-- A route of the main RIB that no route offered for its network beats is kept. -/
theorem mem_mainRib_of_min {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hmin : ∀ v ∈ rs, v.network = s.network → v.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference v) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · exact Or.inr (hmin y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-- A route a router redistributes from its main RIB gives it a candidate for its network. -/
theorem cands_of_redistribute {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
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
  have hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hyo : y ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    have hxl := Array.mem_toList_iff.mpr hx
    obtain ⟨ws, hws⟩ := collect_each hzs hxl
    refine collect_mem hzs hxl hws ?_
    simp [hy, bind, Except.bind, pure, Except.pure] at hws
    simp [← hws]
  obtain ⟨y', hy', hyn⟩ := localBest_network p originated hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source (rs := localBest p originated ++
      (announced ++ received ++ external).filter (fun x => match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs) (x := y')
    (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, hyn]

end LeanBatfish.Model
