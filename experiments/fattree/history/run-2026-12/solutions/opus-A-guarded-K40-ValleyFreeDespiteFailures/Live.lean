import LeanBatfishLib

/-!
# Liveness steps of one router

General facts about one router's update, for routes of a block of networks: a router that
originates a route in the block, or receives one over a session from a neighbor that has a best
route in the block, has a best route in the block after its update.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model Reasoning

/-- A fold whose step keeps, for every route, a route of the same network, and adds one of the
network of the new element. -/
theorem foldl_network {α : Type} (f : Array Route → α → Array Route) (g : α → Route)
    (hf : ∀ acc a, (∀ x ∈ acc, ∃ y ∈ f acc a, y.network = x.network) ∧
      ∃ y ∈ f acc a, y.network = (g a).network) :
    ∀ (l : List α) (init : Array Route),
      (∀ x ∈ init, ∃ y ∈ l.foldl f init, y.network = x.network) ∧
      ∀ a ∈ l, ∃ y ∈ l.foldl f init, y.network = (g a).network
  | [], init => ⟨fun x hx => ⟨x, hx, rfl⟩, by simp⟩
  | a :: l, init => by
    have ih := foldl_network f g hf l (f init a)
    refine ⟨fun x hx => ?_, fun b hb => ?_⟩
    · obtain ⟨y, hy, hyx⟩ := (hf init a).1 x hx
      obtain ⟨z, hz, hzy⟩ := ih.1 y hy
      exact ⟨z, hz, hzy.trans hyx⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨y, hy, hyx⟩ := (hf init b).2
        obtain ⟨z, hz, hzy⟩ := ih.1 y hy
        exact ⟨z, hz, hzy.trans hyx⟩
      · exact ih.2 b hb

theorem setIfInBounds_network {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hn : acc[i].network = r.network) :
    (∀ x ∈ acc, ∃ y ∈ acc.setIfInBounds i r, y.network = x.network) ∧
      ∃ y ∈ acc.setIfInBounds i r, y.network = r.network := by
  have hr : r ∈ acc.setIfInBounds i r := by
    rw [Array.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp [Array.getElem_setIfInBounds]⟩
  refine ⟨fun x hx => ?_, ⟨r, hr, rfl⟩⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
  by_cases hij : i = j
  · subst hij; exact ⟨r, hr, hn.symm⟩
  · refine ⟨acc[j], ?_, rfl⟩
    rw [Array.mem_iff_getElem]
    exact ⟨j, by simp [hj], by rw [Array.getElem_setIfInBounds (by simpa using hj)]; simp [hij]⟩

/-- `localBest` keeps a route of the network of each route it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_network _ id (fun acc r => ?_) rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
  simp only [id]
  split
  · exact ⟨fun x hx => ⟨x, Array.mem_push_of_mem _ hx, rfl⟩, ⟨r, Array.mem_push_self .., rfl⟩⟩
  · rename_i i hfind
    obtain ⟨hi, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
    have hn : acc[i].network = r.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    split
    · rw [Array.set!_eq_setIfInBounds]; exact setIfInBounds_network hi hn
    · exact ⟨fun x hx => ⟨x, hx, rfl⟩, ⟨acc[i], Array.getElem_mem hi, hn⟩⟩


/-- The candidates include a route of the network of each route the router originates from
its old main RIB. -/
theorem cands_of_originated {net : Array Router} {r : Router} {p : BgpProcess}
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
    refine collect_mem horig (x := (name, mech)) (by simpa [bgpOrigination] using hpol) ?_
      (zs := (Router.collect old.main.toList fun x =>
        return (← Bgp.redistribute r.config p pol mech x).toArray).toOption.getD #[]) ?_
    · simp only [hfind]
      cases hc : Router.collect old.main.toList (fun x =>
          return (← Bgp.redistribute r.config p pol mech x).toArray) with
      | error e =>
        exfalso
        obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech))
          (by simpa [bgpOrigination] using hpol)
        simp only [hfind] at hzs
        rw [hc] at hzs; cases hzs
      | ok v => rfl
    · obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech))
        (by simpa [bgpOrigination] using hpol)
      simp only [hfind] at hzs
      rw [hzs]
      exact collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y])
        (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y', hy', hn'⟩ := localBest_network p hyo
  obtain ⟨z, hz, hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy') :
      y' ∈ localBest p originated ++ _ ++ _)
  refine ⟨z, hz, ?_⟩
  have : z.network = y'.network := congrArg Prod.fst hk
  rw [this, hn']

/-- The candidates include a route of the network of each route the router imports from a
neighbor, when its next hop resolves. -/
theorem cands_of_received {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {l : BgpLink} (hl : l ∈ r.bgpLinks) {k : Router} (hk : net[l.sender]? = some k)
    {xs : Array Route} (hxs : k.exports (X l.sender) l.session.reverse = .ok xs)
    {x : Route} (hx : x ∈ xs) {z : Route}
    (hz : Bgp.importRoute r.config l.session x = .ok (some z))
    (hres : resolvedIn oldMain z = true) :
    ∃ y ∈ cands, y.network = z.network := by
  obtain ⟨y, hy, hk'⟩ := (bgpCandidates_mem h).2 l hl k hk xs hxs x hx z hz hres
  exact ⟨y, hy, congrArg Prod.fst hk'⟩


/-- A router sends, over a session without add-path, the export of each best path active in
its main RIB, or that it originated itself when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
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
    · rcases hkeep with hact | ⟨h1, h2⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The router has a best path in the block that it sends to its neighbors. -/
def HasBest (block : Prefix → Bool) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, block r.network = true ∧ (r.nonRouting = true ∨ r.admin ≠ 0) ∧
    ((Rib.ofRoutes x.main).isActive r = true ∨ r.bgp.map (·.receivedFrom) = some .self)

/-- The state a router has after an update: its main RIB is a selection, which has a route
for the prefix of each of its routing base routes, and keeps its base routes of distance and
metric 0. -/
def Started (r : Router) (x : RouterState) : Prop :=
  (∃ rs, x.main = mainRib rs) ∧
  (∀ b ∈ r.base, b.nonRouting = false → ∃ y ∈ x.main, y.network = b.network ∧ y.nonForwarding = false) ∧
  (∀ b ∈ r.base, b.nonRouting = false → b.admin = 0 → b.metric = 0 → b ∈ x.main)

theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A router's update gives a started state. -/
theorem started_of_step {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) (hfwd : AllFwd st) : Started r st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨⟨_, hmain⟩, fun b hb hnr => ?_, fun b hb hnr ha hm => ?_⟩
  · obtain ⟨y, hy, hn⟩ := mainRib_nonempty (p := b.network)
      ⟨b, by simp [hb], rfl, hnr⟩ (rs := r.base ++ _ ++ _ ++ _ ++ _ ++ _)
    rw [← hmain] at hy
    exact ⟨y, hy, hn, hfwd.tables.1 y hy⟩
  · rw [hmain]
    exact mem_mainRib_zero (by simp [hb]) hnr ha hm

/-- The router's next hop `z` resolves by one of its base routes. -/
def resolvesByBase (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len
  | _ => true

theorem resolvedIn_of_started {r : Router} {x : RouterState} (hs : Started r x) {z : Route}
    (h : resolvesByBase r z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvesByBase at h
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at h
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨b, hb, hnr, hnet⟩ := h
    obtain ⟨y, hy, hyn, hyf⟩ := hs.2.1 b hb hnr
    obtain ⟨rs, hrs⟩ := hs.1
    rw [hrs] at hy ⊢
    have := resolvable_mainRib hy hyf (ip := nh) (len := b.network.len.val) b.network.len.isLt
      (by rw [hyn]; exact hnet)
    simp [this]
  · rename_i hnh
    split at h
    · rename_i nh' hnh'; exact absurd hnh' (hnh nh')
    · rfl


/-- A candidate in the block gives a best path in the block. -/
theorem best_of_cand {block : Prefix → Bool} {net : Array Router} {r : Router}
    {X : Nat → RouterState} {input : Input} {st : RouterState} (h : r.step net X input = .ok st)
    {p : BgpProcess} (hp : r.bgp = some p)
    (hcand : ∀ cands, r.bgpCandidates net p X (X r.index) (Rib.ofRoutes (X r.index).main) input =
      .ok cands → ∃ c ∈ cands, block c.network = true) :
    ∃ b ∈ st.bgpBest, block b.network = true := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hc', hcb⟩ := hcand cands hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hc'
  have : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
      (X r.index).bgp cands).2 := by rw [← hres]
  exact ⟨b, this ▸ hb, hbn ▸ hcb⟩

/-- At a router whose base routes are outside the block and whose BGP RIB has no multipath,
a best path in the block gives a best path in the block that is active in the main RIB. -/
theorem hasBest_of_best {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {N : Network} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step N.routers X input = .ok st)
    (hc : N.blockRouterCheck block U menu r = true)
    (hbase : r.base.all (outsideB block ·.network) = true)
    (hall : ∀ k, KeepsBlock block (U k) (X k)) (hst : KeepsBlock block (U r.index) st)
    (hmp : ∀ p, r.bgp = some p → (Bgp.ribSettings p).multipath = false)
    (hnr : ∀ y ∈ U r.index, block y.network = true → y.nonRouting = false ∧ y.admin ≠ 0)
    {b : Route} (hb : b ∈ st.bgpBest) (hbb : block b.network = true) : HasBest block st := by
  obtain ⟨others, hout, hmain⟩ := step_main_block h hc hbase (hall _) (fun l _ => hall _)
    (fun l _ => hall _)
  have hbnr : b.nonRouting = false := (hnr b ((Every.ofKeeps hst).2.2.1 b hb hbb) hbb).1
  have hmain : st.main = mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
    rw [hmain]
    split
    · rename_i p hp
      unfold exposed; simp [hmp p hp]
    · rename_i hp
      obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
      unfold Router.bgpStep at hbgp
      simp [hp, pure, Except.pure] at hbgp
      simp [hbgp.2]
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network) ⟨b, by simp [hb, hbnr], rfl, hbnr⟩
    (rs := others ++ st.bgpBest.filter (!·.nonRouting))
  have hy' := mem_mainRib hy
  rcases Array.mem_append.mp hy' with ho | hf
  · exact absurd (show block y.network = true by rw [hyn]; exact hbb) (hout y ho)
  · have hyb : block y.network = true := by rw [hyn]; exact hbb
    have hyB := (Array.mem_filter.mp hf).1
    refine ⟨y, hyB, hyb, Or.inr (hnr y ((Every.ofKeeps hst).2.2.1 y hyB hyb) hyb).2, Or.inl ?_⟩
    rw [hmain]
    exact isActive_mainRib hy


/-- **Receiving.** A router that reads a neighbor with a best path in the block, all of whose
routes in the block pass the session, has a best path in the block after its update. -/
theorem hasBest_recv {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {N : Network} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step N.routers X input = .ok st)
    (hc : N.blockRouterCheck block U menu r = true)
    (hbase : r.base.all (outsideB block ·.network) = true)
    (hall : ∀ k, KeepsBlock block (U k) (X k)) (hst : KeepsBlock block (U r.index) st)
    {p : BgpProcess} (hp : r.bgp = some p)
    (hmp : ∀ p, r.bgp = some p → (Bgp.ribSettings p).multipath = false)
    (hnr : ∀ y ∈ U r.index, block y.network = true → y.nonRouting = false ∧ y.admin ≠ 0)
    (hstart : Started r (X r.index))
    {l : BgpLink} (hl : l ∈ r.bgpLinks) {k : Router} (hk : N.routers[l.sender]? = some k)
    {pk : BgpProcess} (hpk : k.bgp = some pk) (hap : l.session.reverse.additionalPaths = false)
    (hexp : k.config.exportBgpFromBgpRib = true)
    (htr : ∀ x ∈ U l.sender, block x.network = true → (x.nonRouting = true ∨ x.admin ≠ 0) → ∃ e z,
      Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) ∧ block z.network = true ∧
      resolvesByBase r z = true)
    (hQ : HasBest block (X l.sender)) : HasBest block st := by
  obtain ⟨x, hx, hxb, hxa, hkeep⟩ := hQ
  have hxU : x ∈ U l.sender := (Every.ofKeeps (hall l.sender)).2.2.1 x hx hxb
  obtain ⟨e, z, he, hz, hzb, hzr⟩ := htr x hxU hxb hxa
  obtain ⟨b, hb, hbb⟩ := best_of_cand (block := block) h hp fun cands hcands => by
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
    have hex := exports_mem' hxs hpk hap hx (hkeep.imp id fun h => ⟨hexp, h⟩) he
    obtain ⟨y, hy, hyn⟩ := cands_of_received hcands hl hk hxs hex hz
      (resolvedIn_of_started hstart hzr)
    exact ⟨y, hy, by rw [hyn]; exact hzb⟩
  exact hasBest_of_best h hc hbase hall hst hmp hnr hb hbb

/-- **Originating.** A router that originates a route in the block from a base route of
distance and metric 0, and whose routes in the block are its own or routing routes of
distance 0, has a best path in the block after an update from a started state. -/
theorem hasBest_origin {block : Prefix → Bool} {U : Array Route} {net : Array Router}
    {r : Router} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step net X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p)
    (hst : KeepsBlock block U st) (hstart : Started r (X r.index))
    (hka : r.config.keepsAdmin = true) (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    (hext : ∀ e ∈ r.externalPeers, 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))
    (hlink : ∀ l ∈ r.bgpLinks, 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))
    {c : Route} (hcb : c ∈ r.base) (hcnr : c.nonRouting = false) (ha : c.admin = 0)
    (hm : c.metric = 0) {name : Option String} {mech : OriginMechanism}
    (hpol : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hfind : name.bind r.config.routingPolicies.find? = some pol) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech c = .ok (some y)) (hyb : block y.network = true)
    (hU : ∀ b ∈ U, block b.network = true → b.bgp.map (·.receivedFrom) = some .self ∨
      (b.nonRouting = false ∧ b.admin = 0)) :
    HasBest block st := by
  have hc := hstart.2.2 c hcb hcnr ha hm
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
      (X r.index).bgp cands).2 := by rw [← hres]
  have hadm := bgpCandidates_admin hcands hka hann hagg hext hlink
  obtain ⟨z, hz, hzn⟩ := cands_of_originated hcands hpol hfind hc hy
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hz
  rw [← hbest] at hb
  have hbb : block b.network = true := by rw [hbn, hzn]; exact hyb
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  have hba : b.nonRouting = true ∨ b.admin ≠ 0 := by
    cases hnr : b.nonRouting
    · have := hadm b hbc hnr; right; omega
    · left; rfl
  refine ⟨b, hb, hbb, hba, ?_⟩
  rcases hU b ((Every.ofKeeps hst).2.2.1 b hb hbb) hbb with hs | ⟨hnr, ha'⟩
  · exact Or.inr hs
  · rcases hba with h' | h'
    · rw [hnr] at h'; cases h'
    · exact absurd ha' h'

end FatTree.Trial
