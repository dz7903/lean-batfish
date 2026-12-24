import LeanBatfishLib

/-!
# Facts about one router's update, for the liveness argument

* `base_of_step`: after an update, the main RIB holds the router's connected routes
  (`goodBase`), so the next hops they cover resolve.
* `receive`: a router that reads a neighbor whose best path it imports selects a route for
  that prefix.
* `originate`: a router whose main RIB holds a route that it redistributes into BGP selects a
  route for that prefix.
* `active_after`: a router whose only routes in a block are BGP routes keeps its best path in
  the block active in its main RIB, so it advertises it.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- The connected routes of a router, which every update puts in its main RIB. -/
def goodBase (r : Router) : Array Route :=
  r.base.filter fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding

/-- The next hop of `z` resolves through one of `r`'s connected routes. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate ||
      (goodBase r).any fun c => (List.finRange 33).any fun len => c.network == Prefix.make nh len
  | _ => true

/-- The main RIB is a main RIB, and holds the router's connected routes. -/
def Base (r : Router) (st : RouterState) : Prop :=
  (∃ rs, st.main = mainRib rs) ∧ ∀ c ∈ goodBase r, c ∈ st.main

/-- The keep test of `Router.exportPairs`, without the session-dependent parts. -/
def keepB (k : Router) (ks : RouterState) (b : Route) : Bool :=
  (k.config.exportBgpFromBgpRib && (b.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes ks.main).isActive b

/-- The router selects a route for `d` other than a connected route, which it advertises. -/
def Act (d : Prefix) (r : Router) (st : RouterState) : Prop :=
  ∃ b ∈ st.bgpBest, b.network = d ∧ b ∉ goodBase r ∧ keepB r st b = true

theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem mem_goodBase {r : Router} {c : Route} (h : c ∈ goodBase r) :
    c ∈ r.base ∧ c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false ∧ c.nonForwarding = false := by
  have ⟨h1, h2⟩ := Array.mem_filter.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
  exact ⟨h1, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

theorem base_of_step {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) : Base r st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨⟨_, hmain⟩, fun c hc => ?_⟩
  obtain ⟨hb, ha, hm, hnr, _⟩ := mem_goodBase hc
  rw [hmain]
  exact mem_mainRib_zero (by simp [hb]) hnr ha hm

theorem resolved_of_base {r : Router} {old : RouterState} (hb : Base r old) {z : Route}
    (hz : resolvesB r z = true) : resolvedIn (Rib.ofRoutes old.main) z = true := by
  unfold resolvesB at hz
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Bool.or_eq_true, beq_iff_eq, Array.any_eq_true, List.any_eq_true] at hz
    rcases hz with hz | ⟨i, hi, len, _, hlen⟩
    · simp [hz]
    · obtain ⟨⟨rs, hrs⟩, hgood⟩ := hb
      have hc := hgood _ (Array.getElem_mem hi)
      obtain ⟨_, _, _, _, hf⟩ := mem_goodBase (Array.getElem_mem hi)
      rw [hrs] at hc ⊢
      have := resolvable_mainRib hc hf len.isLt (by simpa using hlen)
      simp [this]
  · rfl

/-- A router sends, over a session without add-path, the export of each best path it keeps. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : keepB k ks r = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold keepB at hkeep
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
    · have hk : (s.advertiseInactive || (k.config.exportBgpFromBgpRib &&
          (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        simp only [Bool.or_eq_true] at hkeep ⊢
        rcases hkeep with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      simp only [hk, he, bind, Except.bind, pure, Except.pure, if_true]
      simp
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem bgpBest_eq {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p) :
    ∃ cands, r.bgpCandidates net p X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok cands ∧
      st.bgp = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands).1 ∧
      st.bgpBest =
        (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem receive {net : Array Router} {r : Router} {X : Nat → RouterState} {st : RouterState}
    (h : r.step net X #[] = .ok st) {p : BgpProcess} (hp : r.bgp = some p) {l : BgpLink}
    (hl : l ∈ r.bgpLinks) {k : Router} (hk : net[l.sender]? = some k) {pk : BgpProcess}
    (hpk : k.bgp = some pk) (hap : l.session.reverse.additionalPaths = false)
    (hbase : Base r (X r.index)) {b : Route} (hb : b ∈ (X l.sender).bgpBest)
    (hkeep : keepB k (X l.sender) b = true) {y z : Route}
    (hy : Bgp.exportRoute k.config l.session.reverse b = .ok (some y))
    (hz : Bgp.importRoute r.config l.session y = .ok (some z)) (hres : resolvesB r z = true) :
    ∃ b' ∈ st.bgpBest, b'.network = z.network := by
  obtain ⟨cands, hc, _, hbest⟩ := bgpBest_eq h hp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hyx := exports_mem' hxs hpk hap hb hkeep hy
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs y hyx z hz
    (resolved_of_base hbase hres)
  have hnet : y'.network = z.network := congrArg Prod.fst hkey
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy'
  exact ⟨b', hbest ▸ hb', hb'n.trans hnet⟩

/-! ## Locally originated routes -/

theorem localBest_net (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  -- The networks of the accumulator only grow.
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    apply ih
    simp only [List.mem_cons] at h
    -- The step keeps every network of `acc` and adds `a`'s.
    have keep : ∀ n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc), y.network = n := by
      intro n ⟨y, hy, hyn⟩
      dsimp only
      split
      · exact ⟨y, Array.mem_push.mpr (Or.inl hy), hyn⟩
      · rename_i i hi
        split
        · obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
          have hnet : acc[i].network = a.network := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
          have hm : n ∈ (acc.set! i a).map (·.network) := by
            rw [Array.set!, Array.map_setIfInBounds, ← hnet]
            have : (acc.map (·.network)).setIfInBounds i acc[i].network = acc.map (·.network) := by
              apply Array.ext
              · simp
              · intro j h1 h2
                rw [Array.getElem_setIfInBounds (by simpa using h1)]
                split <;> simp_all
            rw [this]
            exact Array.mem_map.mpr ⟨y, hy, hyn⟩
          obtain ⟨y', hy', hy'n⟩ := Array.mem_map.mp hm
          exact ⟨y', hy', hy'n⟩
        · exact ⟨y, hy, hyn⟩
    rcases h with (rfl | h) | h
    · right
      dsimp only
      split
      · exact ⟨x, Array.mem_push.mpr (Or.inr rfl), rfl⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        have hnet : acc[i].network = x.network := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
        split
        · exact ⟨x, by rw [Array.set!]; exact Array.mem_setIfInBounds hlt, rfl⟩
        · exact ⟨acc[i], Array.getElem_mem hlt, hnet⟩
    · exact Or.inl h
    · exact Or.inr (keep _ h)

theorem originate {net : Array Router} {r : Router} {X : Nat → RouterState} {st : RouterState}
    {input : Input} (h : r.step net X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p)
    {c0 : Route} (hc0 : c0 ∈ (X r.index).main) {name : Option String} {mech : OriginMechanism}
    {pol : RoutingPolicy} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech c0 = .ok (some y)) :
    ∃ b' ∈ st.bgpBest, b'.network = y.network := by
  obtain ⟨cands, hc, _, hbest⟩ := bgpBest_eq h hp
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hyz : y ∈ zs := collect_mem hzs' (x := c0) (Array.mem_toList_iff.mpr hc0) (zs := #[y])
    (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo := collect_mem horig hnm' hzs hyz
  obtain ⟨y1, hy1, hy1n⟩ := localBest_net p hyo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  have hnet : y2.network = y1.network := congrArg Prod.fst hy2k
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy2
  exact ⟨b', hbest ▸ hb', hb'n.trans (hnet.trans hy1n)⟩

end LeanBatfish.Model

namespace LeanBatfish.Model

open Reasoning Policy

theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨px, _, hpx⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨py, _, hpy⟩ := (selectBgp_best st main old cands).2 y hy
  have hxn : x.network = px := (arrivalOrder_network (mem_keepBest (mem_bestPath hpx))).2
  have hyn : y.network = py := (arrivalOrder_network (mem_keepBest (mem_bestPath hpy))).2
  have : px = py := hxn.symm.trans (hn.trans hyn)
  subst this
  rw [hpx] at hpy
  exact Option.some.inj hpy

theorem active_after {N : Network} {blk : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {r : Router} {X : Nat → RouterState} {st : RouterState}
    (h : r.step N.routers X #[] = .ok st) (hc : N.blockRouterCheck blk U menu r = true)
    (hbo : r.base.all (outsideB blk ·.network) = true) {p : BgpProcess} (hp : r.bgp = some p)
    (hmp : (Bgp.ribSettings p).multipath = false)
    (hold : KeepsBlock blk (U r.index) (X r.index))
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlock blk (U l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlock blk (U l.sender) (X l.sender))
    (hbgp : ∀ l ∈ r.bgpLinks, KeepsBlock blk (U l.sender) (X l.sender))
    (hnr : ∀ x ∈ U r.index, blk x.network = true → x.nonRouting = false)
    {b : Route} (hb : b ∈ st.bgpBest) (hbd : blk b.network = true) :
    (Rib.ofRoutes st.main).isActive b = true := by
  have hkb := step_block h hc hold (by simp) hospf hisis hbgp
  obtain ⟨others, hoth, hmain⟩ := step_main_block h hc hbo hold hospf hisis
  rw [hp] at hmain
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  simp only [] at hmain
  rw [hexp] at hmain
  have hbU : b ∈ U r.index := hkb.1 b (by simp [hb]) hbd
  have hbnr := hnr b hbU hbd
  obtain ⟨cands, _, _, hbest⟩ := bgpBest_eq h hp
  rw [hmain]
  apply isActive_mainRib
  apply mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩)) hbnr
  intro y hy hyn _
  rcases Array.mem_append.mp hy with hy | hy
  · exact absurd (show blk y.network = true by rw [hyn]; exact hbd) (hoth y hy)
  · have hy := (Array.mem_filter.mp hy).1
    rw [hbest] at hy hb
    exact selectBgp_unique hy hb hyn

theorem cand_not_good {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {cands : Array Route} {blk : Prefix → Bool}
    (hc : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements.all (outsideB blk ·.network) = true)
    (hagg : p.aggregates.all (outsideB blk ·.network) = true)
    (hadm : r.config.keepsAdmin = true)
    (hlinks : ∀ l ∈ r.bgpLinks, Bgp.adminCost l.session.localEnd.process (learnedProto l.session) ≠ 0)
    {y : Route} (hy : y ∈ cands) (hyb : blk y.network = true) : y ∉ goodBase r := by
  intro hg
  obtain ⟨_, ha0, _, hnr, _⟩ := mem_goodBase hg
  rcases bgpCandidates_from hc hy with ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, hx⟩ |
      ⟨l, hl, k, _, xs, _, x, _, hx⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hyy⟩
  · rw [redistribute_nonRouting hx] at hnr; cases hnr
  · have := announcementRoute_network hx
    simp only [Array.all_eq_true'] at hann
    exact outside_of_outsideB (hann a ha) (this ▸ hyb)
  · have := importRoute_admin hx hadm
    exact hlinks l hl (this ▸ ha0)
  · simp at ha
  · obtain ⟨a, ha, hn⟩ := aggregateRoutes_network hys y hyy
    simp only [Array.all_eq_true'] at hagg
    exact outside_of_outsideB (hagg a ha) (hn ▸ hyb)

end LeanBatfish.Model
