import experiments.fattree.runs.trial.Graph

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

set_option maxRecDepth 100000

variable {Y : Fin network.size → RouterState}

theorem states_of {k : Nat} (h : k < network.size) : network.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

theorem states_self (i : Fin network.size) : network.states Y (rt i).index = Y i := by
  rw [(router_facts i).index, states_of i.isLt]

theorem step_of (i : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, (rt i).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network step_check i Y #[] (by simp)

theorem y0_bgpRoute : y0.isBgpRoute = true := by
  simp [Route.isBgpRoute, y0_facts.2.2.1, y0_facts.2.2.2.2.2]

theorem learned_bgpRoute {y : Route} (h : Learned y) : y.isBgpRoute = true := by
  simp [Route.isBgpRoute, h.bgp, h.generated]

theorem rt_origin : rt origin = network.routers.getD originIdx default := (getD_rt _).symm

/-- **The candidates for the destination.** -/
theorem cands_spec (i : Fin network.size) (hY : ∀ w, Inv w (Y w)) {p : BgpProcess}
    (hp : (rt i).bgp = some p) {old : RouterState} (hold : old = Y i) {oldMain : Rib}
    {cands : Array Route}
    (hc : (rt i).bgpCandidates network.routers p (network.states Y) old oldMain #[] = .ok cands)
    {c : Route} (hcm : c ∈ cands) (hcn : c.network = FatTree.dst) :
    OK i c ∧ (i = origin → c = y0) ∧ (i ≠ origin → ∃ l ∈ (rt i).bgpLinks, ∃ h : l.sender < network.size,
      ∃ w ∈ (Y ⟨l.sender, h⟩).bgpBest, w.network = FatTree.dst ∧
        c.asPath.size = w.asPath.size + 1 ∧
        c.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp)) := by
  have F := router_facts i
  obtain ⟨p', hp', hagg, hmp, htie, hind⟩ := F.bgp
  rw [hp] at hp'
  cases hp'
  rcases bgpCandidates_from' hc F.rib hind hcm with
    ⟨pol, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ |
      ⟨ys, hys, hy⟩
  · subst hold
    have hxn : x.network = FatTree.dst := (redistribute_network hred).symm.trans hcn
    have hok := (hY i).2.2 x hx hxn
    unfold OK at hok
    split at hok
    · rename_i hi
      subst hi
      rcases hok with rfl | rfl
      · rw [rt_origin] at hp hpol
        have := y0_redistribute p pol hp hpol
        rw [← rt_origin] at this
        rw [this] at hred
        cases hred
        refine ⟨?_, fun _ => rfl, fun h => absurd rfl h⟩
        unfold OK; simp
      · rw [redistribute_bgpRoute y0_bgpRoute] at hred; cases hred
    · rw [redistribute_bgpRoute (learned_bgpRoute hok.1)] at hred; cases hred
  · rw [F.ann] at ha; simp at ha
  · have LF := link_facts i l hl
    rw [getElem?_rt LF.lt] at hk
    have hk2 := Option.some.inj hk
    subst hk2
    rw [states_of LF.lt] at hxs
    obtain ⟨w, hw, hwx⟩ := exports_from hxs (router_facts ⟨l.sender, LF.lt⟩).rib LF.addp LF.gens hx
    have hexp := LF.exp
    rw [getD_rt LF.lt] at hexp
    obtain ⟨name, cname, cp, hpolE, hcE, hcp⟩ := exportOk_spec hexp
    rw [exportRoute_eq hpolE hcE hcp] at hwx
    cases hpre : Bgp.preExport l.session.reverse w with
    | none => rw [hpre] at hwx; cases hwx
    | some pre =>
      rw [hpre] at hwx
      simp only [Option.map_some, Except.ok.injEq, Option.some.injEq] at hwx
      have E := exported_of_post hpre LF.ebgp LF.sc1 LF.sc2
      rw [hwx] at E
      have I := importRoute_spec LF.ebgp LF.imp himp
      have hwn : w.network = FatTree.dst := by rw [← E.network, ← I.network, hcn]
      have hokw := (hY ⟨l.sender, LF.lt⟩).2.1 w hw hwn
      have hwg : GoodPath (dist l.sender) w.asPath ∧ w.generated = false := by
        unfold OK at hokw
        split at hokw
        · rename_i hu0
          have hs0 : l.sender = originIdx := congrArg Fin.val hu0
          rcases hokw with h | h
          · have := E.hasBgp; rw [h, r0_facts.2.1] at this; cases this
          · rw [h, hs0, y0_facts.2.1, dist_origin]
            exact ⟨⟨by simp, by simp⟩, y0_facts.2.2.2.2.2⟩
        · exact ⟨hokw.2, hokw.1.generated⟩
      have hpath : c.asPath = #[AsSet.single l.session.remoteAs] ++ w.asPath := by
        rw [I.asPath, E.asPath]; simp only [Bgp.Session.reverse]
      have hio : i ≠ origin := by
        intro hi
        have hune : (⟨l.sender, LF.lt⟩ : Fin network.size) ≠ origin := by
          intro h
          apply LF.ne
          rw [hi]
          exact congrArg Fin.val h
        obtain ⟨j, hj, hjo⟩ := goodPath_last hwg.1 ((router_facts ⟨l.sender, LF.lt⟩).distPos hune)
        have hloc : l.session.localAs = originAs := by
          apply asDist_zero
          rw [LF.d3, hi]
          exact dist_origin
        have := I.noLoop
        rw [E.asPath, hloc] at this
        rw [containsAs_of (P := #[AsSet.single l.session.reverse.localAs] ++ w.asPath) (j := j + 1)
          (h := by simp; omega) (by rw [Array.getElem_append_right (by simp)]; simpa using hjo)]
          at this
        cases this
      refine ⟨?_, fun h => absurd h hio, fun _ => ⟨l, hl, LF.lt, w, hw, hwn, by rw [hpath]; simp; omega, I.from_⟩⟩
      unfold OK
      simp only [hio, ↓reduceIte]
      refine ⟨⟨I.protocol, I.eBgp, ?_, ?_, ?_, ?_, I.local_⟩, ?_⟩
      · rw [I.weight, E.weight]
      · rw [I.lp, E.lp]
      · rw [I.comms, E.comms]
      · rw [I.generated, E.generated, hwg.2]
      · rw [hpath]
        exact goodPath_cons LF.d1 LF.d2 hwg.1
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys c hy
    rw [hagg] at ha; simp at ha


/-! ## One update -/

/-- What an update of router `i` is made of. -/
theorem step_parts' {i : Fin network.size} {st : RouterState}
    (hst : (rt i).step network.routers (network.states Y) #[] = .ok st) :
    ∃ p cands, (rt i).bgp = some p ∧
      (rt i).bgpCandidates network.routers p (network.states Y) (network.states Y (rt i).index)
        (Rib.ofRoutes (network.states Y (rt i).index).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
        (Rib.ofRoutes (network.states Y (rt i).index).main) (network.states Y (rt i).index).bgp cands ∧
      st.main = mainRib ((rt i).base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have F := router_facts i
  obtain ⟨p, hp, hagg, hmp, htie, hind⟩ := F.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hc, hsel, ?_⟩
  rw [hmain]
  simp only [Router.ospfStep, F.ospf, pure, Except.pure, Except.ok.injEq] at hospf
  simp only [Router.isisStep, F.isis, pure, Except.pure, Except.ok.injEq] at hisis
  simp only [Router.activeStatics, F.stat, Array.toList_empty, Router.collect, pure,
    Except.pure, Except.ok.injEq] at hstat
  simp only [Router.generated, F.gen, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at hgens
  subst hospf hisis hstat hgens
  simp [hp, exposed, hmp]


theorem fwd_rt (i : Fin network.size) : fwdRouterB (rt i) = true :=
  Array.all_eq_true'.mp fwd_check _ (Array.getElem_mem _)

theorem allFwd_states (hY : ∀ w, Inv w (Y w)) (k : Nat) : AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · simp [AllFwd, Every, RouterState.routes]

/-- **Updates keep the invariant.** -/
theorem inv_update (i : Fin network.size) (hY : ∀ w, Inv w (Y w)) :
    Inv i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := step_of i Y
  rw [heq]
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_parts' hst
  have hbest : ∀ y ∈ st.bgpBest, y ∈ cands := fun y hy =>
    mem_selectBgp (Or.inr (by rw [← hsel]; exact hy))
  have hokb : ∀ y ∈ st.bgpBest, y.network = FatTree.dst → OK i y := fun y hy hyn =>
    (cands_spec i hY hp (states_self i) hc (hbest y hy) hyn).1
  refine ⟨step_fwd hst (fwd_rt i) (allFwd_states hY) (by simp), hokb, ?_⟩
  intro y hy hyn
  rw [hmain] at hy
  rcases Array.mem_append.mp (mem_mainRib hy) with hy | hy
  · obtain ⟨hi, rfl⟩ := (router_facts i).base y hy hyn
    unfold OK; simp [hi]
  · exact hokb y (Array.mem_filter.mp hy).1 hyn


/-! ## Converged predicates -/

/-- Router `i` resolves the next hops of all its sessions, and `edge0_0` has its connected
route for the destination. -/
def QConn (i : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ (rt i).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    (i = origin → r0 ∈ x.main)

/-- Router `i` selects a BGP route for the destination, and every one it selects has an AS path
no longer than its distance to `edge0_0`. -/
def QReach (i : Fin network.size) (x : RouterState) : Prop :=
  (∃ w ∈ x.bgpBest, w.network = FatTree.dst ∧ w.bgp.isSome = true) ∧
    ∀ w ∈ x.bgpBest, w.network = FatTree.dst → w.asPath.size ≤ dist i

theorem r0_base : r0 ∈ (rt origin).base := by rw [rt_origin]; exact r0_facts.2.2.2.2.2

/-- **CB-roots for `QConn`**: every update resolves the next hops through connected routes. -/
theorem conn_update (i : Fin network.size) (hY : ∀ w, Inv w (Y w)) :
    QConn i (network.system.update i Y #[]) := by
  have hinv := inv_update i hY
  obtain ⟨st, hst, heq⟩ := step_of i Y
  rw [heq] at hinv ⊢
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_parts' hst
  have hfwd := (AllFwd.tables hinv.1).1
  refine ⟨fun l hl => ?_, fun hi => ?_⟩
  · obtain ⟨c, hc, hnr, hnet⟩ := (link_facts i l hl).conn
    have hcm : c ∈ ((rt i).base ++ st.bgpBest.filter (!·.nonRouting)).filter (!·.nonRouting) :=
      Array.mem_filter.mpr ⟨Array.mem_append_left _ hc, by simp [hnr]⟩
    obtain ⟨y, hy, hyn, _⟩ := bestBy_least (key := Rib.mainPreference) hcm
    have hy' : y ∈ st.main := by rw [hmain]; exact hy
    rw [hmain]
    exact resolvable_mainRib hy (hfwd y hy') (by decide) (hyn.trans hnet)
  · subst hi
    rw [hmain]
    unfold mainRib LeanBatfish.bestBy
    refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr
      ⟨Array.mem_append_left _ r0_base, by simp [r0_facts.2.2.1]⟩, ?_⟩)
    simp [Rib.morePreferred, Rib.mainPreference, r0_facts.2.2.2.1, r0_facts.2.2.2.2.1]

/-- A route `edge0_0` redistributes is among its candidates, up to the route of its prefix. -/
theorem cands_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hrib : r.config.exportBgpFromBgpRib = true) {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simp [hrib]
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hyo : y ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z1, hz1, hz1n⟩ := localBest_network (p := p) hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hz1))
  refine ⟨z, hz, ?_⟩
  have := congrArg Prod.fst hzk
  simp only [sourceKey] at this
  rw [this, hz1n]


theorem bgpBest_of_sel {st : RouterState} {s : Bgp.RibSettings} {m : Rib} {old cands : Array Route}
    (hsel : (st.bgp, st.bgpBest) = selectBgp s m old cands) :
    st.bgpBest = (selectBgp s m old cands).2 := by
  rw [← hsel]

/-- **The CB-root of `edge0_0`**: once it holds its connected route, it selects its own route. -/
theorem reach_root (hY : ∀ w, Inv w (Y w)) (hconn : QConn origin (Y origin)) :
    QReach origin (network.system.update origin Y #[]) := by
  obtain ⟨st, hst, heq⟩ := step_of origin Y
  rw [heq]
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_parts' hst
  have hx : r0 ∈ (network.states Y (rt origin).index).main := by
    rw [states_self]; exact hconn.2 rfl
  have hpo := origin_pol
  rw [← rt_origin, hp] at hpo
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp hpo
  have hred := y0_redistribute p pol (by rw [← rt_origin]; exact hp) (by rw [← rt_origin]; exact hpol)
  rw [← rt_origin] at hred
  obtain ⟨z, hz, hzn⟩ := cands_originated hc (router_facts origin).rib hpol hx hred
  have hall : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → b = y0 := fun b hb hbn =>
    (cands_spec origin hY hp (states_self origin) hc
      (mem_selectBgp (Or.inr (by rw [← bgpBest_of_sel hsel]; exact hb))) hbn).2.1 rfl
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (rt origin).index).main)
    (old := (network.states Y (rt origin).index).bgp) hz
  rw [← bgpBest_of_sel hsel] at hb
  rw [hzn, y0_facts.1] at hbn
  refine ⟨⟨b, hb, hbn, by rw [hall b hb hbn]; exact y0_facts.2.2.1⟩, fun w hw hwn => ?_⟩
  rw [hall w hw hwn, y0_facts.2.1]
  simp


/-! ## The CB-edges -/

theorem length_of_good {d : Nat} {P : AsPath} (h : GoodPath d P) : P.length = P.size := by
  unfold AsPath.length
  congr 1
  rw [Array.filter_eq_self]
  intro s hs
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hs
  obtain ⟨a, ha, _⟩ := h.2 j hj
  simp [ha, AsSet.single]

/-- A route of the destination that a router may hold and that has BGP attributes. -/
theorem ok_bgp {u : Fin network.size} {w : Route} (h : OK u w) (hb : w.bgp.isSome = true) :
    GoodPath (dist u) w.asPath ∧ w.communities = {} := by
  unfold OK at h
  split at h
  · rename_i hu
    rcases h with h | h
    · rw [h, r0_facts.2.1] at hb; cases hb
    · subst hu
      rw [h, y0_facts.2.1, show dist origin = 0 from dist_origin]
      exact ⟨⟨by simp, by simp⟩, y0_facts.2.2.2.1⟩
  · exact ⟨h.2, h.1.comms⟩

theorem asPath_of_some {w : Route} {a : BgpAttrs} (h : w.bgp = some a) : w.asPath = a.asPath := by
  simp [Route.asPath, h]

theorem prefCmp_shorter {a b : Route} (ha : Learned a) (hb : Learned b) {da db : Nat}
    (hga : GoodPath da a.asPath) (hgb : GoodPath db b.asPath) (h : a.asPath.size < b.asPath.size) :
    Bgp.prefCmp a b = 1 ∧ Bgp.prefCmp b a = -1 := by
  obtain ⟨aa, haa⟩ := Option.isSome_iff_exists.mp ha.bgp
  obtain ⟨ab, hab⟩ := Option.isSome_iff_exists.mp hb.bgp
  have wa := ha.weight; have wb := hb.weight; have la := ha.lp; have lb := hb.lp
  have pa := ha.protocol; have pb := hb.protocol
  rw [haa] at wa la; rw [hab] at wb lb
  simp only [Option.getD_some] at wa la wb lb
  have hla := length_of_good hga
  have hlb := length_of_good hgb
  rw [asPath_of_some haa] at hla h
  rw [asPath_of_some hab] at hlb h
  constructor <;>
    simp [Bgp.prefCmp, haa, hab, wa, wb, la, lb, pa, pb, Bgp.cmpHigher, Bgp.cmpLower,
      Bgp.aggregatePreference, hla, hlb, h, Nat.lt_asymm h]


theorem learned_of_ok {v : Fin network.size} (hv : v ≠ origin) {c : Route} (h : OK v c) :
    Learned c ∧ GoodPath (dist v) c.asPath := by
  unfold OK at h
  simp only [hv, ↓reduceIte] at h
  exact h

/-- **The CB-edges**: once a neighbor one hop closer to `edge0_0` selects routes no longer than
its distance, and the router resolves its next hops, it selects routes no longer than its own. -/
theorem reach_edge {v : Fin network.size} {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    (hlt : l.sender < network.size) (hd : dist l.sender + 1 = dist v) (hv : v ≠ origin)
    (hY : ∀ w, Inv w (Y w)) (hu : QReach ⟨l.sender, hlt⟩ (Y ⟨l.sender, hlt⟩))
    (hconn : QConn v (Y v)) : QReach v (network.system.update v Y #[]) := by
  have LF := link_facts v l hl
  obtain ⟨⟨w, hw, hwn, hwb⟩, hwall⟩ := hu
  have hokw := (hY ⟨l.sender, hlt⟩).2.1 w hw hwn
  obtain ⟨hgw, hcw⟩ := ok_bgp hokw hwb
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hwb
  have hcomm : attrs.communities = {} := by
    simpa [Route.communities, hattrs] using hcw
  obtain ⟨pre, hpre⟩ := preExport_some (s := l.session.reverse) hattrs LF.ebgp LF.mode hcomm
  have hexp := LF.exp
  rw [getD_rt hlt] at hexp
  obtain ⟨name, cname, cp, hpolE, hcE, hcp⟩ := exportOk_spec hexp
  have he : Bgp.exportRoute (rt ⟨l.sender, hlt⟩).config l.session.reverse w =
      .ok (some (Bgp.postExport l.session.reverse w.nextHopIp? pre)) := by
    rw [exportRoute_eq hpolE hcE hcp, hpre]; rfl
  have E := exported_of_post hpre LF.ebgp LF.sc1 LF.sc2
  obtain ⟨st, hst, heq⟩ := step_of v Y
  rw [heq]
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_parts' hst
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl (getElem?_rt hlt)
  have hxs0 := hxs
  rw [states_of hlt] at hxs
  obtain ⟨pu, hpu, -⟩ := (router_facts ⟨l.sender, hlt⟩).bgp
  have hein := exports_mem' hxs hpu LF.addp LF.inact hw he
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp E.eBgp
  have hwsize := hwall w hw hwn
  have hd' : dist ((⟨l.sender, hlt⟩ : Fin network.size) : Nat) + 1 = dist v := hd
  have h3 : asDist l.session.localAs = dist v := LF.d3
  have h2 : asDist l.session.remoteAs ≤ dist ((⟨l.sender, hlt⟩ : Fin network.size) : Nat) := LF.d2
  have hnoloop : Bgp.AsPath.containsAs ea.asPath l.session.localAs = false := by
    rw [← asPath_of_some hea, E.asPath]
    apply containsAs_false
    intro j hj
    rcases j with _ | j
    · refine ⟨l.session.reverse.localAs, by simp, ?_⟩
      intro heq
      simp only [Bgp.Session.reverse] at heq
      rw [heq] at h2
      omega
    · simp only [Array.size_append, List.size_toArray, List.length_singleton] at hj
      obtain ⟨b, hb, hbd⟩ := hgw.2 j (by omega)
      refine ⟨b, by rw [Array.getElem_append_right (by simp)]; simpa using hb, ?_⟩
      intro heq
      rw [heq] at hbd
      omega
  have hnh : (Bgp.postExport l.session.reverse w.nextHopIp? pre).nextHopIp? =
      some l.session.remoteIp := by
    rw [Route.nextHopIp?, E.nextHop]; rfl
  obtain ⟨c', hc'⟩ := importRoute_some LF.imp hea hnoloop hnh
  have I := importRoute_spec LF.ebgp LF.imp hc'
  have hres : resolvedIn (Rib.ofRoutes (network.states Y (rt v).index).main) c' = true := by
    rw [states_self]
    unfold resolvedIn
    have hn := I.nextHop
    rw [hnh] at hn
    split
    · rename_i nh hN
      simp only [Route.nextHopIp?, hN, Option.some.injEq] at hn
      subst hn
      simp [hconn.1 l hl]
    · rfl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl (rt ⟨l.sender, hlt⟩) (getElem?_rt hlt) xs hxs0
    _ hein c' hc' hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, I.network, E.network, hwn]
  obtain ⟨l2, hl2, hlt2, w2, hw2, hw2n, hsize, hfrom⟩ :=
    (cands_spec v hY hp (states_self v) hc hy hyn).2.2 hv
  have hfrom' : l2.session.remoteIp = l.session.remoteIp := by
    have := congrArg (fun k => k.2.1) hyk
    simp only [sourceKey] at this
    rw [this, I.from_] at hfrom
    simpa using hfrom.symm
  have hs2 := LF.uniq l2 hl2 hfrom'
  have hfin : (⟨l2.sender, hlt2⟩ : Fin network.size) = ⟨l.sender, hlt⟩ := Fin.ext hs2
  rw [hfin] at hw2
  have hySize : y.asPath.size ≤ dist v := by
    have := hwall w2 hw2 hw2n
    omega
  have hdom : ∀ c ∈ cands, c.network = FatTree.dst → ¬ c.asPath.size ≤ dist v →
      ∀ s ∈ cands, s.network = FatTree.dst → s.asPath.size ≤ dist v →
      ∀ igp arr, Bgp.comparePreference (Bgp.ribSettings p) igp arr c s < 0 ∧
        Bgp.comparePreference (Bgp.ribSettings p) igp arr s c > 0 := by
    intro c hcm hcn hcS s hsm hsn hsS igp arr
    obtain ⟨Lc, Gc⟩ := learned_of_ok hv (cands_spec v hY hp (states_self v) hc hcm hcn).1
    obtain ⟨Ls, Gs⟩ := learned_of_ok hv (cands_spec v hY hp (states_self v) hc hsm hsn).1
    have hp' := prefCmp_shorter Ls Lc Gs Gc (by omega)
    exact Bgp.beats_of_prefCmp _ Ls.local_ Lc.local_ (by rw [hp'.2]; decide) (by rw [hp'.1]; decide)
      igp arr
  have hS := selectBgp_dominant (main := Rib.ofRoutes (network.states Y (rt v).index).main)
    (old := (network.states Y (rt v).index).bgp) (S := fun x => x.asPath.size ≤ dist v)
    ⟨y, hy, hyn, hySize⟩ hdom
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (rt v).index).main)
    (old := (network.states Y (rt v).index).bgp) hy
  rw [hyn] at hbn
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← bgpBest_of_sel hsel] at hb hS
  refine ⟨⟨b, hb, hbn, ?_⟩, fun x hx hxn => hS x hx hxn⟩
  exact (learned_of_ok hv (cands_spec v hY hp (states_self v) hc hbc hbn).1).1.bgp

end FatTree.Plain.K12.Proof
