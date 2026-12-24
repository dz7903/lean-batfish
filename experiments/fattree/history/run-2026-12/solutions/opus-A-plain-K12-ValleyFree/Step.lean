import experiments.fattree.runs.trial.Walk

/-! One router's update in the `plain` fat tree. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

variable {N : Network} {d : Array Nat} {u : Array (List Nat)}

theorem routerOk (h : allB N d u = true) (i : Fin N.size) : RouterOk i.val N.routers[i] := by
  have := ((allB_parts h).2.2.2.1 i.val (by rw [← (allB_parts h).1]; exact i.isLt)).1
  rw [getElem!_eq] at this
  exact routerOk_of this

theorem states_eq (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

/-- What an update of a router of the fat tree is made of. -/
theorem step_structure (h : allB N d u = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) :
    ∃ p cands, N.routers[i].bgp = some p ∧
      N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
        .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp
        cands ∧
      st.main = mainRib (N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have hr := routerOk h i
  obtain ⟨p, hp, _, hmp⟩ := hr.bgp
  have hold : N.states Y N.routers[i].index = Y i := by
    rw [hr.index, states_eq Y i.isLt]
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  rw [hold] at hbgp hstat hgens hospf hisis
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hc, hsel, ?_⟩
  have h1 : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    simp only [hr.ospf] at hospf
    simp [pure, Except.pure] at hospf
    rw [← hospf]
  have h2 : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    simp only [hr.isis] at hisis
    simp [pure, Except.pure] at hisis
    rw [← hisis]
  have h3 : stat = #[] := by
    unfold Router.activeStatics at hstat
    simp only [hr.statics] at hstat
    simp [Router.collect, pure, Except.pure] at hstat
    rw [← hstat]
  have h4 : gens = #[] := by
    unfold Router.generated at hgens
    simp only [hr.gens] at hgens
    simp [pure, Except.pure] at hgens
    rw [← hgens]
  rw [hmain, h1, h2, h3, h4, hp]
  simp [exposed, hmp]

/-- Where the candidates of a router of the fat tree come from: the main RIB through one of
its redistribution policies, or what a neighbor sends. -/
theorem cand_cases {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hrib : r.config.exportBgpFromBgpRib = true) (hann : r.announcements = #[])
    (hagg : p.aggregates = #[]) {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, ((name, mech) = (p.redistributionPolicy, OriginMechanism.redistribute) ∨
        (name, mech) = (p.independentNetworkPolicy, OriginMechanism.network)) ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · left
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [hrib, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hnm
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, pol, hnm, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, _⟩ := mem_collect hannd hy
      rw [hann] at ha; simp at ha
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, ha, _⟩ := mem_collect hextl hy
      simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

theorem lt180 (h : allB N d u = true) (i : Fin N.size) : i.val < 180 := by
  have := i.isLt; simp only [Network.size, (allB_parts h).1] at this; exact this

/-- What a router receives from a neighbor is a learned route made from one of the neighbor's
best paths. -/
theorem recv_learned (h : allB N d u = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) {xs : Array Route}
    (hxs : k.exports (N.states Y l.sender) l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs)
    {y : Route} (hy : Bgp.importRoute N.routers[i].config l.session x = .ok (some y)) :
    ∃ hlt : l.sender < N.size, ∃ r ∈ (Y ⟨l.sender, hlt⟩).bgpBest,
      Learned l.session.reverse l.session r y := by
  have hok := linkOk h (lt180 h i) (by rw [links_eq]; exact hl)
  have hlt : l.sender < N.size := by show l.sender < N.routers.size; rw [(allB_parts h).1]; exact hok.lt
  have hkk : k = N.routers[(⟨l.sender, hlt⟩ : Fin N.size)] := by
    rw [Array.getElem?_eq_getElem hlt] at hk; cases hk; rfl
  have hkr := routerOk h ⟨l.sender, hlt⟩
  rw [← hkk] at hkr
  rw [states_eq Y hlt] at hxs
  obtain ⟨r, hr, hexp⟩ := exports_from hxs hok.addp hok.gen hkr.rib hx
  exact ⟨hlt, r, hr, learned_form (hok.plainExport hk) hok.ebgp hok.impPol hexp hy⟩

/-! ## The invariant -/

/-- A route for the destination that router `i` may hold as best path: its AS path is a walk to
the origin; it carries no community; at the origin, it is the origin's own route; elsewhere,
it is learned. -/
def Good (N : Network) (i : Nat) (y : Route) : Prop :=
  ∃ a, y.bgp = some a ∧ G N i a.asPath.toList ∧ a.communities = {} ∧ y.generated = false ∧
    (i = origin → y.nonRouting = true ∧ a.receivedFrom = .self ∧ a.asPath = #[]) ∧
    (i ≠ origin → y.nonRouting = false ∧ y.protocol = .bgp ∧ a.weight = 0 ∧
      a.localPreference = 100 ∧ a.originMechanism = .learned)

/-- The invariant of router `i`. -/
def Inv (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  (∀ y ∈ x.bgpBest, y.network = dst → Good N i.val y) ∧
  (∀ y ∈ x.main, y.network = dst →
    (i.val = origin → y ∈ N.routers[i].base) ∧ (i.val ≠ origin → y.isBgpRoute = true)) ∧
  AllFwd x

theorem inv_empty (i : Fin N.size) : Inv N i {} := by
  refine ⟨by simp, by simp, ?_⟩
  simp [AllFwd, Every, RouterState.routes]

structure OriginOk (N : Network) (r : Router) (p : BgpProcess) : Prop where
  get : N.routers[origin]? = some r
  bgp : r.bgp = some p
  base : ∀ c ∈ r.base, c.network = dst → c.nonRouting = false ∧ c.isBgpRoute = false ∧
    redistOk r p c p.redistributionPolicy .redistribute = true ∧
    redistOk r p c p.independentNetworkPolicy .network = true ∧ redistSome r p c = true
  some : ∃ c ∈ r.base, c.network = dst

theorem originOk (h : allB N d u = true) : ∃ r p, OriginOk N r p := by
  have ho := (allB_parts h).2.2.2.2.2.1
  unfold originB at ho
  split at ho
  · cases ho
  · rename_i r hr
    split at ho
    · cases ho
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true,
        bne_iff_ne, ne_eq, Bool.not_eq_true', beq_iff_eq] at ho
      obtain ⟨hall, c, hc, hcd⟩ := ho
      refine ⟨r, p, hr, hp, ?_, c, hc, hcd⟩
      intro c hc hcd
      rcases hall c hc with h' | h'
      · exact absurd hcd h'
      · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
        exact ⟨h1, h2, h3, h4, h5⟩

theorem good_of_goodOriginB {N : Network} {y : Route} (h : goodOriginB y = true) :
    y.network = dst ∧ Good N origin y := by
  unfold goodOriginB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h4
  · rename_i a ha
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h4
    obtain ⟨⟨h5, h6⟩, h7⟩ := h4
    refine ⟨h1, a, ha, ?_, h6, h2, fun _ => ⟨h3, h7, h5⟩, fun hne => absurd rfl hne⟩
    rw [h5]; rfl
  · cases h4

theorem redistOk_spec {r : Router} {p : BgpProcess} {c : Route} {name : Option String}
    {mech : OriginMechanism} (h : redistOk r p c name mech = true) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech c = .ok (some y)) : goodOriginB y = true := by
  unfold redistOk at h
  rw [hpol] at h
  simp only [hy] at h
  exact h

theorem origin_router (h : allB N d u = true) (i : Fin N.size) (hio : i.val = origin) :
    ∃ p, OriginOk N N.routers[i] p := by
  obtain ⟨r, p, ho⟩ := originOk h
  have hr : N.routers[i] = r := by
    have := ho.get
    rw [← hio, Array.getElem?_eq_getElem i.isLt] at this
    cases this; rfl
  rw [hr]; exact ⟨p, ho⟩

theorem asPath_eq {r : Route} {a : BgpAttrs} (h : r.bgp = some a) : r.asPath = a.asPath := by
  simp [Route.asPath, h]

/-- **Every candidate for the destination is good**, when the states read are. -/
theorem cand_good (h : allB N d u = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k, Inv N k (Y k)) {p : BgpProcess} {cands : Array Route}
    (hp : N.routers[i].bgp = some p)
    (hc : N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
      .ok cands) {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) : Good N i.val y := by
  have hr := routerOk h i
  obtain ⟨p', hp', hagg, _⟩ := hr.bgp
  rw [hp] at hp'; cases hp'
  rcases cand_cases hc hr.rib hr.ann hagg hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨l, hl, k, hk, xs, hxs, x, hxx, himp⟩
  · have hxn : x.network = dst := by rw [← redistribute_network hred]; exact hyd
    by_cases hio : i.val = origin
    · have hxb := ((hY i).2.1 x hx hxn).1 hio
      obtain ⟨p'', ho⟩ := origin_router h i hio
      have hpp : p'' = p := by have := ho.bgp; rw [hp] at this; cases this; rfl
      subst hpp
      obtain ⟨_, _, h3, h4, _⟩ := ho.base x hxb hxn
      have hg : goodOriginB y = true := by
        rcases hnm with hnm | hnm
        · simp only [Prod.mk.injEq] at hnm; obtain ⟨rfl, rfl⟩ := hnm
          exact redistOk_spec h3 hpol hred
        · simp only [Prod.mk.injEq] at hnm; obtain ⟨rfl, rfl⟩ := hnm
          exact redistOk_spec h4 hpol hred
      rw [hio]; exact (good_of_goodOriginB hg).2
    · have hxb := ((hY i).2.1 x hx hxn).2 hio
      rw [redistribute_bgpRoute hxb] at hred
      cases hred
  · obtain ⟨hlt, r, hr', L⟩ := recv_learned h i Y hl hk hxs hxx himp
    have hok := linkOk h (lt180 h i) (by rw [links_eq]; exact hl)
    have hrd : r.network = dst := by rw [← L.network]; exact hyd
    obtain ⟨a, ha, hga, hca, hgen, _, _⟩ := (hY ⟨l.sender, hlt⟩).1 r hr' hrd
    obtain ⟨ya, hya, hpath, hw, hlp, hcom, hrf, hmech⟩ := L.attrs
    rw [asPath_eq ha] at hpath
    have hG : G N i.val ya.asPath.toList := by
      rw [hpath]
      simp only [Array.toList_append, List.cons_append, List.nil_append]
      exact ⟨l, by rw [links_eq]; exact hl, rfl, hga⟩
    by_cases hio : i.val = origin
    · exfalso
      have hloop := L.noLoop
      rw [asPath_eq ha] at hloop
      have hmem := G_origin_mem h a.asPath.toList _ i.val (lt180 h i) (by
        have := hG; rw [hpath] at this; simpa using this)
      have : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ a.asPath)
          l.session.localAs = true := by
        rw [hok.atOrigin hio]
        apply containsAs_single
        simpa [Bgp.Session.reverse] using hmem
      rw [this] at hloop; cases hloop
    · exact ⟨ya, hya, hG, hcom, by rw [L.generated, hgen], fun h' => absurd h' hio,
        fun _ => ⟨L.nonRouting, L.protocol, hw, hlp, hmech⟩⟩

theorem allFwd_main {x : RouterState} (h : AllFwd x) {y : Route} (hy : y ∈ x.main) :
    y.nonForwarding = false :=
  h y (by simp [RouterState.routes, hy])

/-- **Every update keeps the invariant.** -/
theorem step_inv (h : allB N d u = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k, Inv N k (Y k)) {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : Inv N i st := by
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_structure h i Y hst
  have hr := routerOk h i
  have hbest : ∀ y ∈ st.bgpBest, y.network = dst → Good N i.val y := by
    intro y hy hyd
    have : y ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
      rw [← hsel]; exact hy
    exact cand_good h i Y hY hp hc (mem_selectBgp (Or.inr this)) hyd
  refine ⟨hbest, ?_, ?_⟩
  · intro y hy hyd
    rw [hmain] at hy
    have hy := mem_mainRib hy
    rcases Array.mem_append.mp hy with hy | hy
    · refine ⟨fun _ => hy, fun hio => absurd hyd (hr.base hio y hy)⟩
    · obtain ⟨hy, hnr⟩ := Array.mem_filter.mp hy
      obtain ⟨a, ha, _, _, hgen, hor, hnor⟩ := hbest y hy hyd
      refine ⟨fun hio => ?_, fun hio => ?_⟩
      · have := (hor hio).1; simp [this] at hnr
      · simp [Route.isBgpRoute, ha, hgen]
  · have hf := ((allB_parts h).2.2.2.1 i.val (lt180 h i)).2.1
    rw [getElem!_eq] at hf
    refine step_fwd hst hf ?_ (by simp)
    intro k
    unfold Network.states
    split
    · exact (hY _).2.2
    · simp [AllFwd, Every, RouterState.routes]

/-- What a router needs of its own state to use what it receives: its neighbors' addresses
resolve, and at the origin, the main RIB has a route for the destination. -/
def MainOK (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  (∀ l ∈ N.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (i.val = origin → ∃ c ∈ x.main, c.network = dst)

theorem step_mainOK (h : allB N d u = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k, Inv N k (Y k)) {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : MainOK N i st := by
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_structure h i Y hst
  have hinv := step_inv h i Y hY hst
  refine ⟨fun l hl => ?_, fun hio => ?_⟩
  · have hok := linkOk h (lt180 h i) (by rw [links_eq]; exact hl)
    obtain ⟨c, hc, hcn, hcr⟩ := hok.conn
    rw [Array.getElem?_eq_getElem i.isLt] at hc
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
      (rs := N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting))
      ⟨c, Array.mem_append_left _ hc, hcn, hcr⟩
    have hf : y.nonForwarding = false := allFwd_main hinv.2.2 (by rw [hmain]; exact hy)
    rw [hmain]
    exact resolvable_mainRib hy hf _ hyn
  · obtain ⟨p', ho⟩ := origin_router h i hio
    obtain ⟨c, hc, hcd⟩ := ho.some
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
      (rs := N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting))
      ⟨c, Array.mem_append_left _ hc, hcd, (ho.base c hc hcd).1⟩
    exact ⟨y, by rw [hmain]; exact hy, hyn⟩

end FatTree.Plain.K12.Trial
