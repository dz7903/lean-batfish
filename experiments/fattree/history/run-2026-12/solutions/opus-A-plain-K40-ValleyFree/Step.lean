import experiments.fattree.runs.trial.Cands

/-!
# One router's update, in these networks
-/

namespace FatTree.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

structure RouterFacts (N : Network) (o : Nat) (D : Array Nat) (i : Nat) : Prop where
  index : (rt N i).index = i
  bgp : ∃ p, (rt N i).bgp = some p ∧ p.aggregates = #[] ∧ p.multipathEbgp = false ∧
    p.multipathIbgp = false
  ann : (rt N i).announcements = #[]
  cstat : (rt N i).conditionalStatics = #[]
  gen : (rt N i).vrf.generatedRoutes = #[]
  ospf : (rt N i).ospf = none
  isis : (rt N i).isis = none
  baseFwd : ∀ z ∈ (rt N i).base, z.nonForwarding = false ∧ z.isBgpRoute = false
  baseDst : i ≠ o → ∀ z ∈ (rt N i).base, z.network ≠ dst
  rip : ∀ l ∈ (rt N i).bgpLinks, ∀ l2 ∈ (rt N i).bgpLinks,
    l.session.remoteIp = l2.session.remoteIp → l.sender = l2.sender
  geo : i ≠ o → ∃ l ∈ (rt N i).bgpLinks, dist D l.sender + 1 = dist D i
  dmax : dist D i ≤ 4
  tierAs : tierOfAs N (asn N i) = some (tierN N i)
  tierHost : FatTree.tier (rt N i).config.hostname = some (tierN N i)

structure OrigFacts (N : Network) (o : Nat) : Prop where
  props : ∀ y ∈ origRoutes N o, y.asPath = #[] ∧ y.nonRouting = true ∧ y.generated = false ∧
    ∃ a, y.bgp = some a ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false
  base : ∃ z ∈ (rt N o).base, z.network = dst ∧ z.nonRouting = false
  redist : ∃ p, (rt N o).bgp = some p ∧ ∃ pol,
    p.redistributionPolicy.bind (rt N o).config.routingPolicies.find? = some pol ∧
    ∀ x ∈ (rt N o).base, x.network = dst →
      ∃ y, Bgp.redistribute (rt N o).config p pol .redistribute x = .ok (some y) ∧ y.network = dst

structure Facts (N : Network) (o : Nat) (D : Array Nat) : Prop where
  links : AllLinks N o D
  h0 : dist D o = 0
  hup : up N o o = true
  osize : o < N.size
  inj : ∀ u v, u < N.size → v < N.size → asn N u = asn N v → u = v
  step : N.stepCheck = true
  router : ∀ i, i < N.size → RouterFacts N o D i
  orig : OrigFacts N o

/-- A route for the destination that router `i` may hold as a best path. -/
structure GoodDst (N : Network) (o : Nat) (i : Nat) (y : Route) : Prop where
  chain : Chain N o i y.asPath.toList
  generated : y.generated = false
  attrs : ∃ a, y.bgp = some a ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false
  orig : i = o → y ∈ origRoutes N o

/-- The invariant of every router's state. -/
structure Inv (N : Network) (o : Nat) (i : Nat) (x : RouterState) : Prop where
  main : ∀ z ∈ x.main, z.network = dst → z ∈ (rt N i).base ∨ (z.isBgpRoute = true ∧ i ≠ o)
  best : ∀ y ∈ x.bgpBest, y.network = dst → GoodDst N o i y

/-- The router has updated: its main RIB holds what its base routes offer. -/
def Updated (N : Network) (i : Nat) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ (∀ z ∈ (rt N i).base, z ∈ rs) ∧ ∀ z ∈ rs, z.nonForwarding = false

/-- The router selects a route for the destination, and only routes of its distance. -/
def Sel (D : Array Nat) (i : Nat) (x : RouterState) : Prop :=
  (∃ y ∈ x.bgpBest, y.network = dst) ∧
    ∀ y ∈ x.bgpBest, y.network = dst → y.asPath.length = dist D i

theorem rt_fin (N : Network) (i : Fin N.size) : rt N i = N.routers[i] := by
  unfold rt; simp [Array.getD, i.isLt]

theorem states_eq (N : Network) (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i = Y i := by
  unfold Network.states; simp [i.isLt]

theorem ospfStep_none {r : Router} (h : r.ospf = none) (X : Nat → RouterState) (old : RouterState) :
    r.ospfStep X old = .ok (#[], #[], #[], #[], #[]) := by
  unfold Router.ospfStep; simp [h]; rfl

theorem isisStep_none {net : Array Router} {r : Router} (h : r.isis = none) (X : Nat → RouterState)
    (old : RouterState) : r.isisStep net X old = .ok (#[], #[], #[]) := by
  unfold Router.isisStep; simp [h]; rfl

theorem activeStatics_none {r : Router} (h : r.conditionalStatics = #[]) (m : Rib) :
    r.activeStatics m = .ok #[] := by
  unfold Router.activeStatics; simp [h]; rfl

theorem generated_none {r : Router} (h : r.vrf.generatedRoutes = #[]) (m : Array Route) :
    r.generated m = .ok #[] := by
  unfold Router.generated; simp [h]; rfl

/-- What an update is made of, in these networks. -/
theorem step_struct {N : Network} {o : Nat} {D : Array Nat} (F : Facts N o D) (i : Fin N.size)
    (Y : Fin N.size → RouterState) :
    ∃ p, (rt N i).bgp = some p ∧ p.aggregates = #[] ∧ ∃ cands,
      (rt N i).bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
        .ok cands ∧
      (N.system.update i Y #[]).bgpBest =
        (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 ∧
      (N.system.update i Y #[]).main = mainRib ((rt N i).base ++
        (N.system.update i Y #[]).bgpBest.filter (!·.nonRouting)) := by
  have R := F.router i i.isLt
  obtain ⟨st, hst, hup⟩ := update_ok N F.step i Y #[] (by simp)
  rw [hup]
  rw [← rt_fin] at hst
  obtain ⟨p, hp, hagg, hm1, hm2⟩ := R.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  have hidx : (N.states Y) (rt N i).index = Y i := by rw [R.index]; exact states_eq N Y i
  rw [hidx] at hospf hisis hbgp hstat hgens
  rw [ospfStep_none R.ospf] at hospf
  rw [isisStep_none R.isis] at hisis
  rw [activeStatics_none R.cstat] at hstat
  rw [generated_none R.gen] at hgens
  cases hospf; cases hisis; cases hstat; cases hgens
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, hp, hagg, cands, hc, by rw [← hsel], ?_⟩
  rw [hmain, hp]
  simp [exposed, Bgp.ribSettings, hm1, hm2]


/-! ## Helpers -/

theorem foldl_covers {f : Array Route → Route → Array Route}
    (hf : ∀ acc r, (∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network) ∧
      ∃ y' ∈ f acc r, y'.network = r.network) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ y ∈ acc, ∃ y' ∈ l.foldl f acc, y'.network = y.network) ∧
      ∀ x ∈ l, ∃ y' ∈ l.foldl f acc, y'.network = x.network := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun y hy => ⟨y, hy, rfl⟩, by simp⟩
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (f acc a)
    obtain ⟨hf1, hf2⟩ := hf acc a
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨y1, hy1, he1⟩ := hf1 y hy
      obtain ⟨y2, hy2, he2⟩ := h1 y1 hy1
      exact ⟨y2, hy2, he2.trans he1⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y1, hy1, he1⟩ := hf2
        obtain ⟨y2, hy2, he2⟩ := h1 y1 hy1
        exact ⟨y2, hy2, he2.trans he1⟩
      · exact h2 x hx

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_covers ?_ rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
  intro acc r
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · refine ⟨fun y hy => ?_, ⟨r, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hji : i = j
        · subst hji
          exact ⟨r, by simpa using Array.mem_setIfInBounds hlt, hpi.1.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, by rw [Array.getElem_setIfInBounds_ne (by simpa using hj) hji]⟩
      · simpa using Array.mem_setIfInBounds hlt
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

theorem containsAs_false {p : List AsSet} {a : Nat}
    (h : ∀ s ∈ p, ∃ b, s = AsSet.single b ∧ b ≠ a) :
    Bgp.AsPath.containsAs p.toArray a = false := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_false]
  intro i hi
  obtain ⟨b, hb, hne⟩ := h p[i] (List.getElem_mem _)
  simp only [List.getElem_toArray]
  rw [hb]
  simp [Bgp.AsSet.contains, AsSet.single]; exact fun h => hne h.symm

theorem containsAs_of_mem {p : AsPath} {a : Nat} (h : AsSet.single a ∈ p) :
    Bgp.AsPath.containsAs p a = true := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_true]
  obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp h
  exact ⟨i, hi, by rw [he]; simp [Bgp.AsSet.contains, AsSet.single]⟩

theorem chain_single {N : Network} {o i : Nat} {p : List AsSet} (h : Chain N o i p) :
    ∀ s ∈ p, ∃ u, s = AsSet.single (asn N u) := by
  induction h with
  | nil => simp
  | cons l hl _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, rfl⟩
    · exact ih s hs

theorem asPath_length_of_single {p : AsPath} (h : ∀ s ∈ p.toList, ∃ u, s = AsSet.single u) :
    p.length = p.toList.length := by
  unfold AsPath.length
  rw [Array.filter_eq_self.mpr]
  · simp
  · intro s hs
    obtain ⟨u, rfl⟩ := h s (Array.mem_toList_iff.mpr hs)
    rfl

theorem chain_asPath_length {N : Network} {o i : Nat} {p : AsPath} (h : Chain N o i p.toList) :
    p.length = p.toList.length :=
  asPath_length_of_single fun s hs => let ⟨_, h'⟩ := chain_single h s hs; ⟨_, h'⟩

theorem states_nat (N : Network) (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states; simp [hk]

theorem getElem?_rt {N : Network} {k : Nat} (hk : k < N.size) : N.routers[k]? = some (rt N k) := by
  unfold rt; simp [Array.getD, hk]


/-! ## The candidates for the destination -/

variable {N : Network} {o : Nat} {D : Array Nat}

theorem origRoutes_mem {p : BgpProcess} (hp : (rt N o).bgp = some p) {name : Option String}
    {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination (rt N o).config p)
    (hpol : name.bind (rt N o).config.routingPolicies.find? = some pol) {x y : Route}
    (hx : x ∈ (rt N o).base) (hy : Bgp.redistribute (rt N o).config p pol mech x = .ok (some y))
    (hyd : y.network = dst) : y ∈ origRoutes N o := by
  unfold origRoutes
  simp only [hp]
  rw [List.mem_flatMap]
  refine ⟨x, Array.mem_toList_iff.mpr hx, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨(name, mech), hnm, ?_⟩
  simp [hpol, hy, hyd]

/-- **The candidates for the destination**: at the origin, its own routes; elsewhere, routes
learned from a neighbor's best path. -/
theorem cand_dst (F : Facts N o D) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hInv : ∀ k : Fin N.size, Inv N o k (Y k)) {p : BgpProcess} (hp : (rt N i).bgp = some p)
    (hagg : p.aggregates = #[]) {cands : Array Route}
    (hc : (rt N i).bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
      .ok cands) {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    (i.val = o ∧ y ∈ origRoutes N o) ∨
    (∃ l ∈ (rt N i).bgpLinks, ∃ hl : l.sender < N.size, ∃ x0 ∈ (Y ⟨l.sender, hl⟩).bgpBest,
      x0.network = dst ∧ Learned N i l x0 y ∧
      Bgp.AsPath.containsAs (#[AsSet.single (asn N l.sender)] ++ x0.asPath) (asn N i) = false) := by
  have R := F.router i i.isLt
  rcases cand_from hc R.ann hagg hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩
  · left
    have hxd : x.network = dst := (redistribute_network hred).symm.trans hyd
    rcases (hInv i).main x hx hxd with hxb | ⟨hxb, _⟩
    · have hio : i.val = o := by
        by_cases hne : i.val = o
        · exact hne
        · exact absurd hxd (R.baseDst hne x hxb)
      refine ⟨hio, ?_⟩
      subst hio
      exact origRoutes_mem hp hnm hpol hxb hred hyd
    · rw [redistribute_bgpRoute hxb] at hred; cases hred
  · right
    have f := F.links i i.isLt l hl
    have hk' := rt_eq_of_getElem? hk
    subst hk'
    obtain ⟨p', hp', _⟩ := (F.router l.sender f.lt).bgp
    obtain ⟨x0, hx0, hL, hnc⟩ := learned_of f hp' hxs hx himp
    rw [states_nat N Y f.lt] at hx0
    exact ⟨l, hl, f.lt, x0, hx0, hL.network.symm.trans hyd, hL, hnc⟩

/-- A learned route is good when the best path it comes from is. -/
theorem goodDst_learned (F : Facts N o D) {i : Nat} {l : BgpLink} (hl : l ∈ (rt N i).bgpLinks)
    {x0 y : Route} (hL : Learned N i l x0 y) (hg : GoodDst N o l.sender x0)
    (hnc : Bgp.AsPath.containsAs (#[AsSet.single (asn N l.sender)] ++ x0.asPath) (asn N i) = false)
    (hi : i < N.size) : GoodDst N o i y := by
  have f := F.links i hi l hl
  obtain ⟨a, ha, _, _, hc, _⟩ := hL.attrs
  refine ⟨?_, hL.generated.trans hg.generated, ⟨a, ha, by rw [hc]; simp [CommunitySet.contains], by rw [hc]; simp [CommunitySet.contains]⟩, ?_⟩
  · rw [hL.path]; exact Chain.cons l hl hg.chain
  · intro hio
    subst hio
    have := chain_origin hg.chain f.ne
    have h2 : AsSet.single (asn N i) ∈ #[AsSet.single (asn N l.sender)] ++ x0.asPath := by
      apply Array.mem_append_right
      exact Array.mem_toList_iff.mp this
    rw [containsAs_of_mem h2] at hnc
    cases hnc

/-- Every best path for the destination after an update is good. -/
theorem best_good (F : Facts N o D) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hInv : ∀ k : Fin N.size, Inv N o k (Y k)) :
    ∀ y ∈ (N.system.update i Y #[]).bgpBest, y.network = dst → GoodDst N o i y := by
  obtain ⟨p, hp, hagg, cands, hc, hbest, _⟩ := step_struct F i Y
  intro y hy hyd
  rw [hbest] at hy
  have hy := mem_selectBgp (Or.inr hy)
  rcases cand_dst F i Y hInv hp hagg hc hy hyd with ⟨hio, hyo⟩ | ⟨l, hl, hls, x0, hx0, hx0d, hL, hnc⟩
  · obtain ⟨h1, _, h3, a, ha, h4, h5⟩ := F.orig.props y hyo
    refine ⟨?_, h3, ⟨a, ha, h4, h5⟩, fun _ => hyo⟩
    rw [h1, hio]; exact Chain.nil
  · exact goodDst_learned F hl hL ((hInv ⟨l.sender, hls⟩).best x0 hx0 hx0d) hnc i.isLt

/-- **The invariant holds after every update.** -/
theorem inv_step (F : Facts N o D) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hInv : ∀ k : Fin N.size, Inv N o k (Y k)) : Inv N o i (N.system.update i Y #[]) := by
  have hg := best_good F i Y hInv
  obtain ⟨p, hp, hagg, cands, hc, hbest, hmain⟩ := step_struct F i Y
  refine ⟨fun z hz hzd => ?_, hg⟩
  rw [hmain] at hz
  have hz := mem_mainRib hz
  rcases Array.mem_append.mp hz with hz | hz
  · exact Or.inl hz
  · obtain ⟨hz, hnr⟩ := Array.mem_filter.mp hz
    have g := hg z hz hzd
    obtain ⟨a, ha, _⟩ := g.attrs
    refine Or.inr ⟨by simp [Route.isBgpRoute, ha, g.generated], fun hio => ?_⟩
    have := (F.orig.props z (g.orig hio)).2.1
    simp [this] at hnr


/-! ## Updated routers -/

theorem cand_fwd (F : Facts N o D) (i : Fin N.size) (Y : Fin N.size → RouterState)
    {p : BgpProcess} (hagg : p.aggregates = #[]) {cands : Array Route}
    (hc : (rt N i).bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
      .ok cands) : ∀ y ∈ cands, y.nonForwarding = false := by
  have R := F.router i i.isLt
  intro y hy
  rcases cand_from hc R.ann hagg hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩
  · exact redistribute_fwd hred
  · exact importRoute_fwd himp (exports_fwd hxs x hx)

theorem updated_step (F : Facts N o D) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    Updated N i (N.system.update i Y #[]) := by
  obtain ⟨p, hp, hagg, cands, hc, hbest, hmain⟩ := step_struct F i Y
  have R := F.router i i.isLt
  refine ⟨_, hmain, fun z hz => Array.mem_append_left _ hz, fun z hz => ?_⟩
  rcases Array.mem_append.mp hz with hz | hz
  · exact (R.baseFwd z hz).1
  · have hz := (Array.mem_filter.mp hz).1
    rw [hbest] at hz
    exact cand_fwd F i Y hagg hc z (mem_selectBgp (Or.inr hz))

theorem resolvable_of_updated (F : Facts N o D) {i : Nat} (hi : i < N.size) {x : RouterState}
    (hu : Updated N i x) {l : BgpLink} (hl : l ∈ (rt N i).bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true := by
  have f := F.links i hi l hl
  obtain ⟨rs, hm, hbase, hfwd⟩ := hu
  have hcov := f.covers
  unfold coversB at hcov
  obtain ⟨z, hz, hzp⟩ := Array.any_eq_true'.mp hcov
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hzp
  obtain ⟨⟨hnr, _⟩, hnet⟩ := hzp
  obtain ⟨z', hz', hz'n⟩ := mainRib_nonempty ⟨z, hbase z hz, rfl, hnr⟩
  rw [hm]
  exact resolvable_mainRib hz' (hfwd z' (mem_mainRib hz')) z.network.len.isLt
    (by rw [hz'n]; exact hnet)

theorem cand_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x y : Route} (hx : x ∈ old.main)
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech)) hnm
    refine collect_mem horig hnm hzs ?_
    simp only [] at hzs
    rw [hpol] at hzs
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y]) ?_ (by simp)
    simp [hy, bind, Except.bind, pure, Except.pure]
  obtain ⟨y1, hy1, hn1⟩ := localBest_network (p := p) hyo
  obtain ⟨y2, hy2, hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy1) : y1 ∈ _ ++ _ ++ aggs)
  exact ⟨y2, hy2, (congrArg Prod.fst hk).trans hn1⟩


theorem prefCmp_len {s c : Route} {as ac : BgpAttrs} (hs : s.bgp = some as) (hc : c.bgp = some ac)
    (hws : as.weight = 0) (hwc : ac.weight = 0) (hls : as.localPreference = 100)
    (hlc : ac.localPreference = 100) (hps : s.protocol = .bgp) (hpc : c.protocol = .bgp)
    (hlen : as.asPath.length < ac.asPath.length) : Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 : ¬ ac.asPath.length < as.asPath.length := by omega
  have h2 : ¬ as.asPath.length = ac.asPath.length := by omega
  simp [Bgp.prefCmp, hs, hc, hws, hwc, hls, hlc, hps, hpc, Bgp.cmpHigher, Bgp.cmpLower,
    Bgp.aggregatePreference, hlen, h1]


/-! ## Selection -/

theorem sel_origin (F : Facts N o D) (i : Fin N.size) (hio : i.val = o)
    (Y : Fin N.size → RouterState) (hInv : ∀ k : Fin N.size, Inv N o k (Y k))
    (hU : Updated N i (Y i)) : Sel D i (N.system.update i Y #[]) := by
  have hg := best_good F i Y hInv
  obtain ⟨p, hp, hagg, cands, hc, hbest, _⟩ := step_struct F i Y
  refine ⟨?_, fun y hy hyd => ?_⟩
  · obtain ⟨z0, hz0, hz0d, hz0nr⟩ := F.orig.base
    obtain ⟨rs, hm, hbase, _⟩ := hU
    rw [← hio] at hz0
    obtain ⟨z', hz', hz'n⟩ := mainRib_nonempty ⟨z0, hbase z0 hz0, hz0d, hz0nr⟩
    rw [← hm] at hz'
    have hz'b : z' ∈ (rt N i).base := by
      rcases (hInv i).main z' hz' hz'n with h | ⟨_, h⟩
      · exact h
      · exact absurd hio h
    obtain ⟨p', hp', pol, hpol, hred⟩ := F.orig.redist
    rw [← hio] at hp' hpol hred
    rw [hp] at hp'
    cases hp'
    obtain ⟨y, hy, hyd⟩ := hred z' hz'b hz'n
    have hnm : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        bgpOrigination (rt N i).config p := by
      unfold bgpOrigination; split <;> simp
    obtain ⟨c', hc', hc'n⟩ := cand_originated hc hnm hpol hz' hy
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hc'
    rw [hbest]
    exact ⟨b, hb, hbn.trans (hc'n.trans hyd)⟩
  · have g := hg y hy hyd
    have h1 := (F.orig.props y (g.orig hio)).1
    rw [h1, hio, F.h0]
    rfl

theorem sel_other (F : Facts N o D) (i : Fin N.size) (hio : i.val ≠ o)
    (Y : Fin N.size → RouterState) (hInv : ∀ k : Fin N.size, Inv N o k (Y k))
    (hU : Updated N i (Y i)) (hlow : ∀ j : Fin N.size, dist D j < dist D i → Sel D j (Y j)) :
    Sel D i (N.system.update i Y #[]) := by
  have R := F.router i i.isLt
  obtain ⟨p, hp, hagg, cands, hc, hbest, _⟩ := step_struct F i Y
  obtain ⟨l, hl, hgeo⟩ := R.geo hio
  have f := F.links i i.isLt l hl
  let k : Fin N.size := ⟨l.sender, f.lt⟩
  obtain ⟨⟨x0, hx0, hx0d⟩, hlen⟩ := hlow k (by show dist D l.sender < _; omega)
  have g := (hInv k).best x0 hx0 hx0d
  obtain ⟨a0, ha0, hna, hne⟩ := g.attrs
  have hl0 : x0.asPath.toList.length = dist D l.sender := by
    rw [← chain_asPath_length (g.chain)]; exact hlen x0 hx0 hx0d
  have hnc : Bgp.AsPath.containsAs (#[AsSet.single (asn N l.sender)] ++ x0.asPath) (asn N i) =
      false := by
    have : #[AsSet.single (asn N l.sender)] ++ x0.asPath =
        (AsSet.single (asn N l.sender) :: x0.asPath.toList).toArray := by simp
    rw [this]
    apply containsAs_false
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, rfl, fun h => f.ne (F.inj _ _ f.lt i.isLt h)⟩
    · obtain ⟨u, hu, rfl, hdu⟩ := chain_nodes F.links F.h0 g.chain f.lt (by show x0.asPath.toList.length ≤ dist D l.sender; omega) s hs
      refine ⟨_, rfl, fun h => ?_⟩
      have := F.inj _ _ hu i.isLt h
      subst this
      have hdu' : dist D i < dist D l.sender := hdu
      omega
  obtain ⟨p', hp', _⟩ := (F.router l.sender f.lt).bgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl (getElem?_rt f.lt)
  rw [states_nat N Y f.lt] at hxs
  obtain ⟨x, hx, y, himp, hL, hnh⟩ := learned_live f hp' hxs hx0 ha0 hna hne hnc
  have hres : resolvedIn (Rib.ofRoutes (Y i).main) y = true := by
    unfold resolvedIn
    rw [hnh]
    simp only [Bool.or_eq_true]
    exact Or.inr (resolvable_of_updated F i.isLt hU hl)
  rw [← states_nat N Y f.lt] at hxs
  obtain ⟨y', hy', hky⟩ := (bgpCandidates_mem hc).2 l hl (rt N l.sender) (getElem?_rt f.lt) xs hxs
    x hx y himp hres
  have hy'd : y'.network = dst := (congrArg Prod.fst hky).trans (hL.network.trans hx0d)
  -- Every learned candidate for the destination is good, hence long enough.
  have hcand : ∀ c ∈ cands, c.network = dst → ∃ l' ∈ (rt N i).bgpLinks,
      ∃ hl' : l'.sender < N.size, ∃ x0' ∈ (Y ⟨l'.sender, hl'⟩).bgpBest, x0'.network = dst ∧
        Learned N i l' x0' c ∧ GoodDst N o i c := by
    intro c hc' hcd
    rcases cand_dst F i Y hInv hp hagg hc hc' hcd with ⟨h, _⟩ | ⟨l', hl', hls', x0', hx0', hx0'd, hL', hnc'⟩
    · exact absurd h hio
    · exact ⟨l', hl', hls', x0', hx0', hx0'd, hL',
        goodDst_learned F hl' hL' ((hInv ⟨l'.sender, hls'⟩).best x0' hx0' hx0'd) hnc' i.isLt⟩
  have hlenc : ∀ c ∈ cands, c.network = dst → dist D i ≤ c.asPath.length := by
    intro c hc' hcd
    obtain ⟨_, _, _, _, _, _, _, gc⟩ := hcand c hc' hcd
    rw [chain_asPath_length (gc.chain)]
    exact chain_len F.links F.h0 gc.chain i.isLt
  have hS : y'.asPath.length = dist D i := by
    obtain ⟨l', hl', hls', x0', hx0', hx0'd, hL', gc⟩ := hcand y' hy' hy'd
    obtain ⟨a', ha', _, _, _, _, hrf', _⟩ := hL'.attrs
    obtain ⟨a, ha, _, _, _, _, hrf, _⟩ := hL.attrs
    have hrr := congrArg (fun q => q.2.1) hky
    simp only [sourceKey, ha', ha, Option.map_some, hrf', hrf, Option.some.injEq,
      ReceivedFrom.ip.injEq] at hrr
    have hsame := R.rip l' hl' l hl hrr
    have hk' : (⟨l'.sender, hls'⟩ : Fin N.size) = k := Fin.ext hsame
    rw [hk'] at hx0'
    have g' := (hInv k).best x0' hx0' hx0'd
    rw [chain_asPath_length (gc.chain), hL'.path, List.length_cons,
      ← chain_asPath_length g'.chain, hlen x0' hx0' hx0'd]
    show dist D l.sender + 1 = _
    omega
  have hsel := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y i).main)
    (old := (Y i).bgp) (S := fun c => c.asPath.length = dist D i) ⟨y', hy', hy'd, hS⟩
    (by
      intro c hc' hcd hcS s hs hsd hsS igp arr
      obtain ⟨_, _, _, _, _, _, hLc, _⟩ := hcand c hc' hcd
      obtain ⟨_, _, _, _, _, _, hLs, _⟩ := hcand s hs hsd
      obtain ⟨ac, hac, hwc, hlc, _, hmc, _⟩ := hLc.attrs
      obtain ⟨as, has, hws, hls, _, hms, _⟩ := hLs.attrs
      have hc1 := hlenc c hc' hcd
      have hlt : as.asPath.length < ac.asPath.length := by
        have e1 : c.asPath = ac.asPath := by simp [Route.asPath, hac]
        have e2 : s.asPath = as.asPath := by simp [Route.asPath, has]
        rw [← e1, ← e2]
        omega
      obtain ⟨h1, h2⟩ := prefCmp_len has hac hws hwc hls hlc hLs.protocol hLc.protocol hlt
      exact Bgp.beats_of_prefCmp _ (by simp [has, BgpAttrs.isTrackableLocal, hms])
        (by simp [hac, BgpAttrs.isTrackableLocal, hmc]) h1 h2 igp arr)
  unfold Sel
  rw [hbest]
  refine ⟨?_, fun z hz hzd => hsel z hz hzd⟩
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy'
  exact ⟨b, hb, hbn.trans hy'd⟩

end FatTree.VF
