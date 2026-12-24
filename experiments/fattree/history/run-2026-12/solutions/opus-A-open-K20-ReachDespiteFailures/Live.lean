import LeanBatfishLib

/-!
# Generic facts for the liveness argument

Facts about one router's update, for any network: what it sends, what it originates, and when
it selects a route for a prefix.
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model Reasoning Policy

/-- The condition under which a router sends a best path (`exportPairs`), weakened to what does
not depend on the session. -/
def keepB (k : Router) (ks : RouterState) (r : Route) : Bool :=
  (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes ks.main).isActive r

/-- `exports_mem`, for any best path the router keeps for export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : keepB k ks r = true) {e : Route}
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
    · unfold keepB at hkeep
      rcases Bool.or_eq_true _ _ ▸ hkeep with h | h
      · simp only [Bool.and_eq_true] at h
        simp [h.1, h.2, he, bind, Except.bind, pure, Except.pure]
      · simp [h, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A routing route of key (0, 0) is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (ha : b.admin = 0)
    (hm : b.metric = 0) (hnr : b.nonRouting = false) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The base routes of key (0, 0) of router `r` are in main RIB `main`, a main RIB. -/
def ConnOk (r : Router) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ r.base, b.admin = 0 → b.metric = 0 → b.nonRouting = false →
    b ∈ x.main

theorem connOk_step {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) : ConnOk r st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨_, hmain, fun b hb ha hm hnr => ?_⟩
  rw [hmain]
  refine mem_mainRib_zero ?_ ha hm hnr
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

/-- Router `r` has a connected route of key (0, 0) for a prefix containing `nh`. -/
def connCovers (r : Router) (nh : Ip) : Bool :=
  r.base.any fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding &&
    (List.range 33).any fun len => if h : len < 33 then b.network == Prefix.make nh ⟨len, h⟩ else false

theorem resolvable_of_connCovers {r : Router} {x : RouterState} (hc : ConnOk r x) {nh : Ip}
    (h : connCovers r nh = true) : Bgp.resolvable (Rib.ofRoutes x.main) nh = true := by
  obtain ⟨rs, hrs, hin⟩ := hc
  unfold connCovers at h
  obtain ⟨b, hb, h⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, len, _, hlen⟩ := h
  split at hlen
  · rename_i hl
    have hbm := hin b hb ha hm hnr
    rw [hrs] at hbm ⊢
    exact resolvable_mainRib hbm hnf hl (by simpa using hlen)
  · cases hlen

theorem map_set_network (acc : Array Route) (i : Nat) (r : Route) (h : i < acc.size)
    (hr : r.network = acc[i].network) :
    (acc.set! i r).map (·.network) = acc.map (·.network) := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.set!_eq_setIfInBounds, Array.map_setIfInBounds]
    rw [Array.getElem_setIfInBounds h2]
    split
    · subst_vars; simp [hr]
    · rfl

theorem foldl_networks (f : Array Route → Route → Array Route)
    (hf : ∀ acc a, (∀ n ∈ acc.map (·.network), n ∈ (f acc a).map (·.network)) ∧
      a.network ∈ (f acc a).map (·.network)) :
    ∀ (l : List Route) (acc : Array Route) (x : Route), (x ∈ l ∨ x.network ∈ acc.map (·.network)) →
      x.network ∈ (l.foldl f acc).map (·.network) := by
  intro l
  induction l with
  | nil => intro acc x h; simpa using h
  | cons a as ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).2
      · exact Or.inl h
    · exact Or.inr ((hf acc a).1 _ h)

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  suffices x.network ∈ (localBest p rs).map (·.network) by
    obtain ⟨y, hy, he⟩ := Array.mem_map.mp this
    exact ⟨y, hy, he⟩
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_networks _ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  dsimp only
  split
  · exact ⟨fun n hn => by simp only [Array.map_push, Array.mem_push]; exact Or.inl hn, by simp⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hm : a.network ∈ acc.map (·.network) := Array.mem_map.mpr ⟨acc[i], Array.getElem_mem hlt, hp.1⟩
    split
    · rw [map_set_network acc i a hlt hp.1.symm]
      exact ⟨fun n hn => hn, hm⟩
    · exact ⟨fun n hn => hn, hm⟩

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  repeat' split at h
  all_goals try simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, reduceCtorEq,
    Except.ok.injEq, Option.some.injEq] at h
  all_goals try (subst h; simp; done)
  all_goals try (subst h; simp_all; done)
  all_goals (simp only [bind, Except.bind] at h; split at h; · cases h
             rename_i o ho
             have := process_protocol ho
             split at h
             · simp only [Except.ok.injEq, Option.some.injEq] at h
               subst h; rw [this]; simp_all
             · cases h)


/-- The best paths an update selects are among its candidates, and it selects one for every
prefix it has a candidate for. -/
theorem step_cands {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p) :
    ∃ cands, r.bgpCandidates net p X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok cands ∧
      (∀ b ∈ st.bgpBest, b ∈ cands) ∧ (∀ c ∈ cands, ∃ b ∈ st.bgpBest, b.network = c.network) := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨cands, hc, fun b hb => ?_, fun c hc' => ?_⟩
  · have : b ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands).2 := by
      rw [← heq]; exact hb
    exact mem_selectBgp (Or.inr this)
  · obtain ⟨b, hb, hn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hc'
    rw [← heq] at hb
    exact ⟨b, hb, hn⟩

/-- A candidate is redistributed (non-routing), learned (BGP), or an announcement or aggregate. -/
theorem cand_kind {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) {y : Route} (hy : y ∈ cands) :
    y.nonRouting = true ∨ y.protocol = .bgp ∨ y.protocol = .ibgp := by
  rcases bgpCandidates_from h hy with ⟨_, _, _, _, h1⟩ | ⟨a, ha, _⟩ | ⟨_, _, _, _, _, _, _, _, h3⟩ |
      ⟨_, _, _, _, h4⟩ | ⟨ys, h5, hy5⟩
  · exact Or.inl (redistribute_nonRouting h1)
  · rw [hann] at ha; simp at ha
  · exact Or.inr (importRoute_protocol h3)
  · exact Or.inr (importRoute_protocol h4)
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network h5 y hy5
    rw [hagg] at ha; simp at ha

/-- **The origin selects a route it can send**: a router that redistributes, from its main
RIB, route `c0` into `o0` selects a route for `o0`'s prefix; if every such route it may select is
either `c0`-like (connected, routing) or carries BGP attributes and was originated by it, it
selects one of the latter. -/
theorem root_good {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p)
    (hex : r.config.exportBgpFromBgpRib = true) {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {c0 o0 : Route} (hc0 : c0 ∈ (X r.index).main)
    (ho : Bgp.redistribute r.config p pol .redistribute c0 = .ok (some o0))
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    (hU : ∀ b ∈ st.bgpBest, b.network = o0.network →
      (b.nonRouting = false ∧ b.protocol = .connected) ∨
      (b.bgp.isSome = true ∧ (b.bgp.map (·.receivedFrom)) = some .self)) :
    ∃ b ∈ st.bgpBest, b.network = o0.network ∧ b.bgp.isSome = true ∧ keepB r st b = true := by
  obtain ⟨cands, hc, hsub, hne⟩ := step_cands h hp
  -- `o0` is originated.
  have horig : ∃ y ∈ cands, y.network = o0.network := by
    have hc' := hc
    unfold Router.bgpCandidates at hc'
    obtain ⟨originated, horig, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    simp only [pure, Except.pure, Except.ok.injEq] at hc'
    have hmemp : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if r.config.exportBgpFromBgpRib then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      simp [hex]
    obtain ⟨zs, hzs0⟩ := collect_each horig hmemp
    have hzs := hzs0
    simp only [hpol] at hzs
    have ho0 : o0 ∈ originated := by
      refine collect_mem horig hmemp hzs0 ?_
      refine collect_mem hzs (Array.mem_toList_iff.mpr hc0) (zs := #[o0]) ?_ (by simp)
      simp [ho, bind, Except.bind, pure, Except.pure]
    obtain ⟨y, hy, hyn⟩ := localBest_network (p := p) ho0
    obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
      (Array.mem_append_left _ (Array.mem_append_left _ hy))
    refine ⟨y', ?_, ?_⟩
    · rw [← hc']; exact hy'
    · have : y'.network = y.network := congrArg Prod.fst hk
      rw [this, hyn]
  obtain ⟨y, hy, hyn⟩ := horig
  obtain ⟨b, hb, hbn⟩ := hne y hy
  rw [hyn] at hbn
  have hkind := cand_kind hc hann hagg (hsub b hb)
  rcases hU b hb hbn with ⟨hnr, hpr⟩ | ⟨hbgp, hself⟩
  · exfalso
    rcases hkind with h1 | h1 | h1
    · rw [hnr] at h1; cases h1
    · rw [hpr] at h1; cases h1
    · rw [hpr] at h1; cases h1
  · refine ⟨b, hb, hbn, hbgp, ?_⟩
    simp [keepB, hex, hself]


/-- **A route passes on**: if a neighbor selects and keeps for export a route that it exports
and the router imports with a next hop that resolves, the router selects a route for its
prefix. -/
theorem child_best {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p)
    {l : BgpLink} (hl : l ∈ r.bgpLinks) {k : Router} (hk : net[l.sender]? = some k)
    {pk : BgpProcess} (hkp : k.bgp = some pk) (hap : l.session.reverse.additionalPaths = false)
    {x : Route} (hx : x ∈ (X l.sender).bgpBest) (hkeep : keepB k (X l.sender) x = true)
    {y z : Route} (hy : Bgp.exportRoute k.config l.session.reverse x = .ok (some y))
    (hz : Bgp.importRoute r.config l.session y = .ok (some z))
    (hres : resolvedIn (Rib.ofRoutes (X r.index).main) z = true) :
    ∃ b ∈ st.bgpBest, b.network = z.network := by
  obtain ⟨cands, hc, _, hne⟩ := step_cands h hp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hyxs := exports_mem' hxs hkp hap hx hkeep hy
  obtain ⟨c, hc', hsk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs y hyxs z hz hres
  obtain ⟨b, hb, hbn⟩ := hne c hc'
  exact ⟨b, hb, hbn.trans (congrArg Prod.fst hsk)⟩

/-- A selected routing route in the block is matched by an active selected route. -/
theorem active_of_best {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {N : Network} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step N.routers X input = .ok st)
    (hc : N.blockRouterCheck block U menu r = true)
    (hbase : r.base.all (outsideB block ·.network) = true)
    (hold : KeepsBlock block (U r.index) (X r.index))
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlock block (U l.sender) (X l.sender))
    {p : BgpProcess} (hp : r.bgp = some p) (hmp : (Bgp.ribSettings p).multipath = false)
    {b : Route} (hb : b ∈ st.bgpBest) (hblk : block b.network = true) (hnr : b.nonRouting = false) :
    ∃ m ∈ st.bgpBest, m.network = b.network ∧ (Rib.ofRoutes st.main).isActive m = true := by
  obtain ⟨others, hoth, hmain⟩ := step_main_block h hc hbase hold hospf hisis
  simp only [hp] at hmain
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hexp] at hmain
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩), rfl, hnr⟩
  have hm' := mem_mainRib hm
  rcases Array.mem_append.mp hm' with ho | hf
  · exact absurd (show block m.network = true by rw [hmn]; exact hblk) (hoth m ho)
  · refine ⟨m, (Array.mem_filter.mp hf).1, hmn, ?_⟩
    rw [hmain]
    exact isActive_mainRib hm

end FatTree.Open.K20.Trial
