import experiments.fattree.runs.trial.Defs

/-! General lemmas about updates, used for the fat tree. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem set_net {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hnet : acc[i].network = r.network) :
    ∀ y ∈ acc, ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, hnet.symm⟩
    simp only [Array.set!, Array.setIfInBounds, hi, dite_true]
    exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
  · refine ⟨acc[j], ?_, rfl⟩
    simp only [Array.set!, Array.setIfInBounds, hi, dite_true]
    exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [Array.getElem_set, hij]⟩

theorem foldl_net (f : Array Route → Route → Array Route)
    (hf : ∀ acc a, (∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) ∧
      ∃ y' ∈ f acc a, y'.network = a.network) (x : Route) :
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
      · exact Or.inr (hf acc x).2
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := (hf acc a).1 y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

/-- `localBest` keeps a route for each network it is given. -/
theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_net _ ?_ x _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨a, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    split
    · exact ⟨set_net hlt hp.1, (set_net hlt hp.1 acc[i] (Array.getElem_mem hlt)).elim
        fun y' hy' => ⟨y', hy'.1, hy'.2.trans hp.1⟩⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hp.1⟩⟩


/-- A route the router originates by redistribution has a candidate of its network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hn : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {w : Route}
    (hw : Bgp.redistribute r.config p pol mech x = .ok (some w)) :
    ∃ y ∈ cands, y.network = w.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hn' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, OriginMechanism.network)]
    else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hn
  obtain ⟨zs, hzs⟩ := collect_each horig hn'
  have hwz : w ∈ zs := by
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[w]) (Array.mem_toList_iff.mpr hx)
      (by simp [hw, bind, Except.bind, pure, Except.pure]) (by simp)
  have hwo : w ∈ originated := collect_mem horig hn' hzs hwz
  obtain ⟨y, hy, hyn⟩ := localBest_net (p := p) hwo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  exact ⟨y', hy', (congrArg Prod.fst hk).trans hyn⟩


/-- A router sends, over a session without add-path, the export of each best path it keeps for
export: active, or originated by itself. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self) ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · rcases hkeep with ⟨h1, h2⟩ | hact
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


theorem mem_sendOne {i : Router} {l : BgpLink} {k : Router} (hk : network.routers[l.sender]? = some k)
    {x x' y : Route}
    (hx : Bgp.exportRoute k.config l.session.reverse x = .ok (some x') ∨
      (x.isBgpRoute = false ∧ Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?) = .ok (some x')))
    (hy : Bgp.importRoute i.config l.session x' = .ok (some y)) : y ∈ sendOne i l x := by
  unfold sendOne
  rw [hk]
  dsimp only
  rcases hx with hx | ⟨hb, hx⟩
  · rw [hx]; dsimp only; rw [hy]; simp
  · rw [hb, hx]; dsimp only; rw [hy]; simp

/-- Where a candidate in the block comes from: a redistributed route of the main RIB, or a
route a neighbor holds as best path or in its main RIB, sent and imported. -/
theorem cand_trace {r : Router} {p : BgpProcess} {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {cands : Array Route}
    (h : r.bgpCandidates network.routers p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    (hlinks : r.bgpLinks.all fun l =>
      match network.routers[l.sender]? with
      | some k =>
        !l.session.reverse.additionalPaths &&
          l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
          inU blk (U l.sender) (sendFitsB blk (U r.index) k l.session.reverse r.config l.session)
      | none => true)
    {y : Route} (hy : y ∈ cands) (hyin : blk y.network = true) :
    (∃ pol mech, ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ x ∈ (X l.sender).bgpBest ++ (X l.sender).main, blk x.network = true ∧
      y ∈ sendOne r l x) := by
  rcases bgpCandidates_from h hy with h1 | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x', hx', hyi⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · exact Or.inl h1
  · rw [hann] at ha; simp at ha
  · right
    simp only [Array.all_eq_true'] at hlinks
    have hl' := hlinks l hl
    rw [hk] at hl'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl'
    obtain ⟨⟨hadd, hgen⟩, _⟩ := hl'
    have hx'in : blk x'.network = true := by rw [← (importRoute_network hyi).1]; exact hyin
    obtain ⟨x, hxU, hxin, hex⟩ := exports_inBlock (block := blk)
      (U := (X l.sender).bgpBest ++ (X l.sender).main) hxs
      (fun z hz _ => Array.mem_append_left _ hz) (fun z hz _ => Array.mem_append_right _ hz)
      hadd (fun g hg => (Array.all_eq_true_iff_forall_mem.mp hgen) g hg) hx' hx'in
    exact ⟨l, hl, x, hxU, hxin, mem_sendOne hk hex hyi⟩
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [hagg] at ha; simp at ha

end FatTree.Plain.K4.Sol
