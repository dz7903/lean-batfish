import experiments.fattree.runs.trial.Update

/-!
# The verification conditions of the CB-graph

`inv_update`: updates keep the invariant. `root_conn`, `root_sel`: the CB-roots.
`edge_sel`: the CB-edges.
-/

namespace FatTree.PlainReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

variable {N : Network} {P : Params}

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem allFwd_states {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N P w (Y w)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · exact allFwd_empty

/-- An update, under `Quiet`, is the router's step. -/
theorem update_step (hstep : N.stepCheck = true) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y #[] = st := by
  obtain ⟨st, h1, h2⟩ := update_ok N hstep v Y #[] (by simp)
  exact ⟨st, h1, h2⟩

/-- **Updates keep the invariant.** -/
theorem inv_step (hF : ∀ w, RouterFacts N P w) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {v : Fin N.size} {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv N P v st := by
  obtain ⟨p, cands, hp, _, hc, hsel, hmain⟩ := step_shape (hF v) hst
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hsel]
  refine ⟨step_fwd hst (hF v).fwd (allFwd_states hY) (by simp), ?_, ?_⟩
  · intro x hx _
    rw [hmain] at hx
    rcases Array.mem_append.mp (mem_mainRib hx) with h | h
    · exact Or.inl h
    · exact Or.inr (Array.mem_filter.mp h).1
  · intro x hx hxd
    rw [hbest] at hx
    exact cand_good hF hY hp hc (mem_selectBgp (Or.inr hx)) hxd

/-- **CB-root `conn`**: every update resolves the next hops of the sessions, and the origin keeps
its connected route. -/
theorem conn_step (hF : ∀ w, RouterFacts N P w) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {v : Fin N.size} {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Q N P v .conn st := by
  obtain ⟨p, cands, hp, _, hc, hsel, hmain⟩ := step_shape (hF v) hst
  have hfwd := (AllFwd.tables (inv_step hF hY hst).1).1
  refine ⟨fun l hl => ?_, fun ho => ?_⟩
  · obtain ⟨c, hcb, hnr, hcn⟩ := ((hF v).links l hl).conn
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[v].base ++
      st.bgpBest.filter (!·.nonRouting)) ⟨c, Array.mem_append_left _ hcb, rfl, hnr⟩
    have hyf := hfwd y (hmain ▸ hy)
    rw [hmain]
    exact resolvable_mainRib hy hyf c.network.len.isLt (by rw [hyn]; exact hcn)
  · obtain ⟨_, hob, honr, hoa, hom, _⟩ := (hF v).origin ho
    rw [hmain]
    exact mem_mainRib_of_zero (Array.mem_append_left _ hob) honr hoa hom

/-- A redistributed route gives a candidate of its network. -/
theorem cands_of_redist {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {nm : Option String × OriginMechanism} (hnm : nm ∈ policiesOf r.config p) {pol : RoutingPolicy}
    (hpol : nm.1.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hred : Bgp.redistribute r.config p pol nm.2 x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    obtain ⟨name, mech⟩ := nm
    simp only [] at hpol hred
    obtain ⟨zs, hzs⟩ := collect_each horig hnm
    refine collect_mem horig hnm hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network (p := p) hyo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy1) : y1 ∈ _ ++ _ ++ _)
  exact ⟨y2, hy2, by rw [← hy1n]; exact congrArg Prod.fst hy2k⟩

/-- At the origin, no route for the destination arrives from a neighbor: its path ends with the
origin's AS. -/
theorem origin_no_received (hF : ∀ w, RouterFacts N P w) {v : Fin N.size} (ho : v.val = P.o)
    {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {r y : Route} {attrs : BgpAttrs}
    (hattrs : r.bgp = some attrs) (hg : Good P l.sender r) (hm : Moved l.session r y attrs) :
    False := by
  have lf := (hF v).links l hl
  obtain ⟨a0, ha0, _, _, hv, hd⟩ := hg
  rw [hattrs] at ha0; cases ha0
  have hdu : P.dist l.sender ≠ 0 := ((hF ⟨l.sender, lf.lt⟩).other (fun h => lf.ne (h.trans ho.symm))).1
  have hsz : 0 < attrs.asPath.size := by omega
  obtain ⟨a, ha, ha1, ha0⟩ := hv (attrs.asPath.size - 1) (by omega)
  have hasO : a = P.asO := ha0 (by omega)
  have hloc : l.session.localAs = P.asO := lf.asLocal0 (((hF v).origin ho).1)
  have := hm.noLoop
  rw [← Bool.not_eq_true, containsAs_iff] at this
  apply this
  refine ⟨attrs.asPath.size - 1 + 1, by simp; omega, ?_⟩
  rw [Array.getElem_append_right (by simp)]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel]
  rw [ha, contains_single, hasO, hloc]

/-- **CB-root `sel`** at the origin: once it holds its connected route for the destination, it
selects its own route, with an empty AS path. -/
theorem sel_origin (hF : ∀ w, RouterFacts N P w) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {v : Fin N.size} (ho : v.val = P.o) (hconn : Q N P v .conn (Y v))
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    Q N P v .sel st := by
  obtain ⟨p, cands, hp, _, hc, hsel, _⟩ := step_shape (hF v) hst
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hsel]
  obtain ⟨_, _, _, _, _, hodst, _, hsome⟩ := (hF v).origin ho
  refine ⟨?_, fun x hx hxd => ?_⟩
  · simp only [redistSomeB, hp, List.any_eq_true] at hsome
    obtain ⟨nm, hnm, h⟩ := hsome
    obtain ⟨name, mech⟩ := nm
    simp only [] at h
    split at h
    · cases h
    · rename_i pol hpol
      split at h
      · rename_i y0 hred
        obtain ⟨y', hy', hy'n⟩ := cands_of_redist hc hnm hpol (hconn.2 ho) hred
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy'
        refine ⟨b, hbest ▸ hb, ?_⟩
        rw [hbn, hy'n, redistribute_network hred, hodst]
      · cases h
  · rw [hbest] at hx
    rcases cand_dst hF hY hp hc (mem_selectBgp (Or.inr hx)) hxd with ⟨_, hloc⟩ |
      ⟨l, hl, _, r, _, _, attrs, hattrs, hg, hm⟩
    · simp only [localOkB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hloc
      obtain ⟨_, hb⟩ := hloc
      unfold Route.asPath
      split at hb
      · rename_i a ha
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hb
        simp [ha, hb.1.1]
      · cases hb
    · exact (origin_no_received hF ho hl hattrs hg hm).elim

/-- A received route with a shorter AS path beats one with a longer AS path. -/
theorem prefCmp_shorter {c s : Route} {ac as : BgpAttrs} (hc : c.bgp = some ac)
    (hs : s.bgp = some as) (hcw : ac.weight = 0) (hsw : as.weight = 0)
    (hcl : ac.localPreference = 100) (hsl : as.localPreference = 100)
    (hcp : c.protocol = .bgp) (hsp : s.protocol = .bgp)
    (hlen : AsPath.length as.asPath < AsPath.length ac.asPath) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  unfold Bgp.prefCmp
  simp only [hc, hs, Option.getD_some, hcw, hsw, hcl, hsl, hcp, hsp]
  have h1 : Bgp.cmpLower (AsPath.length ac.asPath) (AsPath.length as.asPath) = -1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher, hlen]
  have h2 : Bgp.cmpLower (AsPath.length as.asPath) (AsPath.length ac.asPath) = 1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher, hlen, Nat.not_lt.mpr (Nat.le_of_lt hlen)]
  rw [h1, h2]
  simp [Bgp.cmpHigher, List.find?]

/-- **CB-edge `sel`**: once the parent selects a shortest route and the router resolves its
next hops, the router selects routes no longer than its distance. -/
theorem sel_edge (hF : ∀ w, RouterFacts N P w) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {v u : Fin N.size} (ho : v.val ≠ P.o) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hlu : l.sender = u.val) (hd : P.dist v = P.dist u + 1)
    (hQu : Q N P u .sel (Y u)) (hconn : Q N P v .conn (Y v))
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    Q N P v .sel st := by
  obtain ⟨p, cands, hp, _, hc, hsel, _⟩ := step_shape (hF v) hst
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hsel]
  have lf := (hF v).links l hl
  have hk : N.routers[l.sender]? = some (N.routers[l.sender]'lf.lt) :=
    Array.getElem?_eq_getElem lf.lt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hYu : N.states Y l.sender = Y u := by
    rw [hlu]; exact states_val Y u
  rw [hYu] at hxs
  -- The parent's route.
  obtain ⟨⟨r, hr, hrd⟩, hQall⟩ := hQu
  have hrs := hQall r hr hrd
  obtain ⟨a0, hb0, _, hcomm0, hv0, _⟩ := (hY u).2.2 r hr hrd
  obtain ⟨_, _, _, hmode, _, _⟩ := exportOk_parts lf.exp
  have heb : l.session.reverse.isEbgp = true := lf.ebgp
  obtain ⟨pre, hpre⟩ := preExport_exists hb0 heb hmode hcomm0
  have hu' : (⟨l.sender, lf.lt⟩ : Fin N.size) = u := Fin.ext hlu
  obtain ⟨pk, hpk, _⟩ := (hF ⟨l.sender, lf.lt⟩).bgp
  have hx := (mem_exports lf.exp hpk hxs).mpr ⟨r, hr, pre, hpre, rfl⟩
  obtain ⟨attrs, hattrs, hpn, _, hpnh, hpp, a, ha, hapath, _⟩ := preExport_facts hpre heb
  rw [hb0] at hattrs; cases hattrs
  obtain ⟨hen, _, _, henh, b, hb, hbpath, _⟩ := postExport_facts heb hpnh hpp ha r.nextHopIp?
  -- No AS loop: the router is farther from the origin than every AS on the path.
  have hra : r.asPath = a0.asPath := by simp [Route.asPath, hb0]
  have hloop : Bgp.AsPath.containsAs b.asPath l.session.localAs = false := by
    rw [hbpath, hapath, ← Bool.not_eq_true, containsAs_cons, containsAs_iff]
    rintro (hci | ⟨j, hj, hcj⟩)
    · have h1 := lf.asLocal
      have h2 := lf.asRemote
      rw [show l.session.reverse.localAs = l.session.remoteAs from rfl] at hci
      rw [hci] at h2
      rw [h2, hlu] at h1
      omega
    · obtain ⟨c, hc', hc1, _⟩ := hv0 j hj
      rw [hc', contains_single] at hcj
      rw [hcj, lf.asLocal] at hc1
      rw [hra] at hrs
      omega
  have hnh : (Bgp.postExport l.session.reverse r.nextHopIp? pre).nextHopIp? = some l.session.remoteIp := by
    generalize Bgp.postExport l.session.reverse r.nextHopIp? pre = X at henh ⊢
    simp [Route.nextHopIp?, henh, Bgp.Session.reverse]
  obtain ⟨y, hy⟩ := importRoute_exists (c := N.routers[v].config) lf.imp hb hloop hnh
  obtain ⟨_, nh, _, _, hnh', hyn, _, hyp, hynh, ay, hay, _, _, _, _, hayrf, _⟩ :=
    importRoute_facts lf.imp lf.ebgp hy
  rw [hnh] at hnh'; cases hnh'
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) y = true := by
    unfold resolvedIn
    rw [hynh]
    simp [hconn.1 l hl]
  rw [← hYu] at hxs
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs _ hx y hy hres
  have hyd : y.network = dst := by rw [hyn, hen, hpn, hrd]
  have hy'd : y'.network = dst := by rw [← hyd]; exact congrArg Prod.fst hkey
  -- `y'` is no longer than the router's distance.
  have hS : y'.asPath.size ≤ P.dist v := by
    rcases cand_dst hF hY hp hc hy' hy'd with ⟨ho', _⟩ |
      ⟨l', hl', hlt', r', hr', hr'd, attrs', hattrs', _, hm'⟩
    · exact absurd ho' ho
    · obtain ⟨a', ha', hpath', _, _, _, hrf', _⟩ := hm'.bgpAttrs
      have hrf : y'.bgp.map (·.receivedFrom) = y.bgp.map (·.receivedFrom) :=
        congrArg (fun k => k.2.1) hkey
      rw [ha', hay] at hrf
      simp only [Option.map_some, Option.some.injEq, hrf', hayrf, ReceivedFrom.ip.injEq] at hrf
      have hsame := lf.uniq l' hl' hrf
      have hu'' : (⟨l'.sender, hlt'⟩ : Fin N.size) = u := Fin.ext (hsame.trans hlu)
      rw [hu''] at hr'
      have := hQall r' hr' hr'd
      have hr'a : r'.asPath = attrs'.asPath := by simp [Route.asPath, hattrs']
      rw [hr'a] at this
      have hy'a : y'.asPath = a'.asPath := by simp [Route.asPath, ha']
      rw [hy'a, hpath']
      simp
      omega
  refine ⟨?_, fun x hx hxd => ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy'
    exact ⟨b, hbest ▸ hb, hbn.trans hy'd⟩
  · rw [hbest] at hx
    refine selectBgp_dominant (S := fun x => x.asPath.size ≤ P.dist v) ⟨y', hy', hy'd, hS⟩ ?_ x hx hxd
    intro c hcin hcd hnc s hsin hsd hss igp arr
    -- Both are received routes.
    have recv : ∀ z ∈ cands, z.network = dst → ∃ az, z.bgp = some az ∧ az.weight = 0 ∧
        az.localPreference = 100 ∧ az.originMechanism = .learned ∧ z.protocol = .bgp := by
      intro z hz hzd
      rcases cand_dst hF hY hp hc hz hzd with ⟨ho', _⟩ | ⟨_, _, _, _, _, _, _, _, _, hm⟩
      · exact absurd ho' ho
      · obtain ⟨az, haz, _, hw, hlp, hmech, _, _⟩ := hm.bgpAttrs
        exact ⟨az, haz, hw, hlp, hmech, hm.protocol⟩
    obtain ⟨ac, hac, hcw, hcl, hcm, hcp⟩ := recv c hcin hcd
    obtain ⟨as, has, hsw, hsl, hsm, hsp⟩ := recv s hsin hsd
    obtain ⟨ac', hac', _, _, hcv, _⟩ := cand_good hF hY hp hc hcin hcd
    obtain ⟨as', has', _, _, hsv, _⟩ := cand_good hF hY hp hc hsin hsd
    rw [hac] at hac'; cases hac'
    rw [has] at has'; cases has'
    have hca : c.asPath = ac.asPath := by simp [Route.asPath, hac]
    have hsa : s.asPath = as.asPath := by simp [Route.asPath, has]
    simp only [hca] at hnc
    simp only [hsa] at hss
    have hlen : AsPath.length as.asPath < AsPath.length ac.asPath := by
      rw [length_of_valid hcv, length_of_valid hsv]; omega
    obtain ⟨h1, h2⟩ := prefCmp_shorter hac has hcw hsw hcl hsl hcp hsp hlen
    exact Bgp.beats_of_prefCmp _ (by simp [has, BgpAttrs.isTrackableLocal, hsm])
      (by simp [hac, BgpAttrs.isTrackableLocal, hcm]) h1 h2 igp arr

end FatTree.PlainReach
