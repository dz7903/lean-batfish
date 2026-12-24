import experiments.fattree.runs.trial.Inv

/-!
# The converged predicates and the verification conditions of the CB-graph

Two predicates per router:

* `conn`: the router's main RIB resolves the address of every BGP neighbor, and at
  `edge0_0` it holds the connected route for the destination;
* `route`: the router selects a route for the destination whose AS path is as long as the
  router's distance to `edge0_0`, and every route it selects for the destination is that long.

`conn` holds after any update (`conn_update`). `route` holds at `edge0_0` after an update
from a state in `conn` (`origin_update`), and at another router after an update from a state
in `conn`, when a neighbor one hop nearer is in `route` (`route_update`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] network

inductive Idx
  | conn
  | route
  deriving DecidableEq, Repr

def oF : Fin n := ⟨o, o_lt⟩

theorem dist_o : dist o = 0 := by
  rw [← asDist_asv o_lt, asDist_origin]

/-- The converged predicates. -/
def Q (v : Fin n) : Idx → RouterState → Prop
  | .conn, x =>
    (∀ l ∈ (network.routers[v]).bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    (v.1 = o → ∃ y ∈ x.main, y ∈ (network.routers[v]).base ∧ y.network = FatTree.dst)
  | .route, x =>
    (∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ r.asPath.length = dist v ∧
      ((r.bgp.map (·.receivedFrom)) == some .self ||
        (Rib.ofRoutes x.main).isActive r) = true) ∧
    ∀ r ∈ x.bgpBest, r.network = FatTree.dst → r.asPath.length = dist v

/-! ## `conn` -/

theorem conn_update {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (v : Fin n) :
    Q v .conn (network.system.update v Y #[]) := by
  obtain ⟨st, p, cands, hup, hp, hc, heq, hmain, hfwd⟩ := update_spec hY v
  have hinv := inv_update v Y #[] rfl hY
  rw [hup] at hinv ⊢
  have fv := facts v
  have hmf := (AllFwd.tables hfwd).1
  refine ⟨fun l hl => ?_, fun hvo => ?_⟩
  · obtain ⟨b, hb, hnr, hnet⟩ := (linkFacts (fv.links l hl)).conn
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := (network.routers[v]).base ++
      st.bgpBest.filter (!·.nonRouting)) ⟨b, Array.mem_append_left _ hb, hnet, hnr⟩
    have hy' : y ∈ st.main := by rw [hmain]; exact hy
    rw [hmain]
    exact resolvable_mainRib hy (hmf y hy') (by decide) hyn
  · obtain ⟨_, _, ⟨b, hb, hbd⟩, hbase⟩ := origin_spec hp (fv.origin hvo)
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := (network.routers[v]).base ++
      st.bgpBest.filter (!·.nonRouting)) ⟨b, Array.mem_append_left _ hb, hbd, (hbase b hb hbd).1⟩
    have hy' : y ∈ st.main := by rw [hmain]; exact hy
    have := hinv.2.2.2 y hy' hyn
    rw [if_pos hvo] at this
    exact ⟨y, hy', this, hyn⟩

/-! ## `route` at `edge0_0` -/

/-- A route redistributed from the main RIB gives a candidate for its network. -/
theorem cand_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {pol : RoutingPolicy} (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol .redistribute x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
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
          (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzo : z ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[z]) ?_ (by simp)
    simp [hz, bind, Except.bind, pure, Except.pure]
  obtain ⟨w, hw, hwn⟩ := localBest_mem p hzo
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (rs := localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
      match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hw))
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hyk
  simp only [sourceKey] at this
  rw [this, hwn]

theorem asPath_of {r : Route} {a : BgpAttrs} (h : r.bgp = some a) : r.asPath = a.asPath := by
  simp [Route.asPath, h]

theorem origin_update {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w))
    (hconn : Q oF .conn (Y oF)) : Q oF .route (network.system.update oF Y #[]) := by
  obtain ⟨st, p, cands, hup, hp, hc, heq, hmain, hfwd⟩ := update_spec hY oF
  have hinv := inv_update oF Y #[] rfl hY
  rw [hup] at hinv ⊢
  have fv := facts oF
  obtain ⟨y, hy, hyb, hyd⟩ := hconn.2 rfl
  obtain ⟨pol, hpol, _, hbase⟩ := origin_spec hp (fv.origin rfl)
  obtain ⟨_, z, hz, _⟩ := hbase y hyb hyd
  obtain ⟨c, hc', hcn⟩ := cand_originated hc hpol hy hz
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y oF).main) (old := (Y oF).bgp) hc'
  rw [← heq] at hb
  have hbd : b.network = FatTree.dst := by
    rw [hbn, hcn, redistribute_network hz, hyd]
  have horig : ∀ r ∈ st.bgpBest, r.network = FatTree.dst → OriginOk r := by
    intro r hr hrd
    have := hinv.2.2.1 r hr hrd
    unfold BgpOk at this
    rw [if_pos (show oF.1 = o from rfl)] at this
    exact this
  have hlen : ∀ r ∈ st.bgpBest, r.network = FatTree.dst → r.asPath.length = dist oF := by
    intro r hr hrd
    obtain ⟨_, _, _, a, ha, hpa, _⟩ := horig r hr hrd
    rw [asPath_of ha, hpa]
    exact dist_o.symm
  refine ⟨⟨b, hb, hbd, hlen b hb hbd, ?_⟩, hlen⟩
  obtain ⟨_, _, _, a, ha, _, _, hrf⟩ := horig b hb hbd
  simp [ha, hrf]

/-! ## `route` over a link -/

theorem beats_len {c s : Route} {ac as : BgpAttrs} (hc : c.bgp = some ac) (hs : s.bgp = some as)
    (hw : ac.weight = as.weight) (hlp : ac.localPreference = as.localPreference)
    (hpc : c.protocol = .bgp) (hps : s.protocol = .bgp)
    (hlen : as.asPath.length < ac.asPath.length) : Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 : ¬ ac.asPath.length < as.asPath.length := by omega
  simp [Bgp.prefCmp, hc, hs, hw, hlp, hpc, hps, Bgp.cmpHigher, Bgp.cmpLower,
    Bgp.aggregatePreference, hlen, h1]

theorem learned_len {v : Nat} {r : Route} (h : LearnedOk v r) :
    ∃ a l, r.bgp = some a ∧ a.asPath = (l.map AsSet.single).toArray ∧ WalkFrom (asv v) l ∧
      r.asPath.length = l.length := by
  obtain ⟨_, _, _, a, ha, _, _, _, _, l, hp, hw⟩ := h
  exact ⟨a, l, ha, hp, hw, by rw [asPath_of ha, hp, length_singles]⟩

theorem route_update {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (v : Fin n)
    (hvo : v.1 ≠ o) {l : BgpLink} (hl : l ∈ (network.routers[v]).bgpLinks) (hu : l.sender < n)
    (hd : dist l.sender + 1 = dist v) (hQu : Q ⟨l.sender, hu⟩ .route (Y ⟨l.sender, hu⟩))
    (hconn : Q v .conn (Y v)) : Q v .route (network.system.update v Y #[]) := by
  let u : Fin n := ⟨l.sender, hu⟩
  obtain ⟨st, p, cands, hup, hp, hc, heq, hmain, hfwd⟩ := update_spec hY v
  have hinv := inv_update v Y #[] rfl hY
  rw [hup] at hinv ⊢
  have fv := facts v
  have fu := facts u
  have lf := linkFacts (fv.links l hl)
  -- Every candidate is learned, at least as long as the distance.
  have hcand : ∀ c ∈ cands, c.network = FatTree.dst → LearnedOk v c := fun c hc' hcd =>
    ((cands_spec hY v hp hc hc' hcd).2 hvo).1
  have hdv : asDist (asv v) = dist v := asDist_asv v.2
  have hdu : asDist (asv l.sender) = dist l.sender := asDist_asv hu
  have hge : ∀ c ∈ cands, c.network = FatTree.dst → dist v ≤ c.asPath.length := by
    intro c hc' hcd
    obtain ⟨_, l', _, _, hw, hlen⟩ := learned_len (hcand c hc' hcd)
    rw [hlen, ← hdv]
    exact walk_dist _ _ hw
  -- The neighbor sends its route, one hop longer.
  obtain ⟨⟨r, hr, hrd, hrlen, hkeep⟩, hall⟩ := hQu
  have hok := (hY u).2.2.1 r hr hrd
  obtain ⟨hproto, _, a, ha, hcomm, l', hp', hw⟩ := hok.attrs
  have hk : network.routers[l.sender]? = some network.routers[u] :=
    Array.getElem?_eq_getElem hu
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have he := exportRoute_eq (c := network.routers[u].config) lf.plain ha hcomm
    (by rw [hproto]; decide)
  obtain ⟨pu, hpu, _⟩ := fu.bgp
  have hxs' := hxs
  rw [states_fin Y u] at hxs'
  have hmem := exports_mem' hxs' hpu lf.noAdd hr (by rw [fu.ribExport]; simpa using hkeep) he
  have hl'len : l'.length = asDist (asv l.sender) := by
    rw [hdu, ← hrlen, asPath_of ha, hp', length_singles]
  have hpath : #[AsSet.single l.session.reverse.localAs] ++ a.asPath =
      ((asv l.sender :: l').map AsSet.single).toArray := by
    rw [hp', prepend_singles]
    simp only [Bgp.Session.reverse, lf.remoteAs]
  have himp := importRoute_eq (c := (network.routers[v]).config) lf.ebgp lf.noImport
    (r := sentRoute l.session.reverse r a) rfl (ip := l.session.reverse.localIp) rfl
  have hnc : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ a.asPath)
      l.session.localAs = false := by
    rw [hpath, lf.localAs]
    apply Bool.eq_false_iff.mpr
    rw [Ne, containsAs_singles]
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · have h1 := asv_inj v.2 hu h
      rw [← h1] at hd
      omega
    · have h2 := walk_short _ _ hw hl'len _ h
      rw [hdv, hdu] at h2
      omega
  simp only [sentRoute, hnc, Bool.false_eq_true, ↓reduceIte] at himp
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs _ hmem _ himp (by
    simp only [resolvedIn, recvRoute]
    simp only [Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or]
    exact hconn.1 l hl)
  have hyd : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this]
    exact hrd
  -- That candidate is as long as the distance.
  have hylen : y.asPath.length = dist v := by
    obtain ⟨l2, hl2, a2, hya2, hrf, hu2, r'', hr'', hrd'', a'', ha'', hpa⟩ :=
      ((cands_spec hY v hp hc hy hyd).2 hvo).2
    have hsrc := congrArg (fun k => k.2.1) hyk
    simp only [sourceKey, hya2, recvRoute, Option.map_some, Option.some.injEq,
      ReceivedFrom.ip.injEq] at hsrc
    rw [hrf] at hsrc
    have hs2 := lf.uniq l2 hl2 (ReceivedFrom.ip.inj hsrc)
    have hu2' : (⟨l2.sender, hu2⟩ : Fin n) = u := Fin.ext hs2
    rw [hu2'] at hr''
    have hlen'' := hall r'' hr'' hrd''
    rw [asPath_of hya2, hpa]
    rw [asPath_of ha''] at hlen''
    have hok'' := (hY u).2.2.1 r'' hr'' hrd''
    obtain ⟨_, _, a3, ha3, _, l3, hp3, _⟩ := hok''.attrs
    rw [ha''] at ha3
    cases ha3
    rw [hp3, prepend_singles, length_singles]
    rw [hp3, length_singles] at hlen''
    simp only [List.length_cons, hlen'']
    exact hd
  -- The selected routes are as long as the distance.
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := FatTree.dst) (S := fun x => x.asPath.length = dist v)
    ⟨y, hy, hyd, hylen⟩ (by
      intro c hc' hcd hcs s hs hsd hss igp arr
      obtain ⟨hpc, _, _, ac, hac, _, hwc, hlpc, hmc, _⟩ := hcand c hc' hcd
      obtain ⟨hps, _, _, as, has, _, hws, hlps, hms, _⟩ := hcand s hs hsd
      have hlt : as.asPath.length < ac.asPath.length := by
        have := hge c hc' hcd
        rw [asPath_of hac] at this hcs
        rw [asPath_of has] at hss
        omega
      obtain ⟨h1, h2⟩ := beats_len hac has (by rw [hwc, hws]) (by rw [hlpc, hlps]) hpc hps hlt
      exact Bgp.beats_of_prefCmp _ (by simp [has, hms, BgpAttrs.isTrackableLocal])
        (by simp [hac, hmc, BgpAttrs.isTrackableLocal]) h1 h2 igp arr)
  rw [← heq] at hdom
  have hall' : ∀ x ∈ st.bgpBest, x.network = FatTree.dst → x.asPath.length = dist v :=
    fun x hx hxd => hdom x hx hxd
  refine ⟨?_, hall'⟩
  -- A selected route, active in the main RIB.
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← heq] at hb
  have hbd : b.network = FatTree.dst := hbn.trans hyd
  have hbok := hinv.2.2.1 b hb hbd
  unfold BgpOk at hbok
  rw [if_neg hvo] at hbok
  obtain ⟨w, hw', hwn⟩ := mainRib_nonempty (rs := (network.routers[v]).base ++
    st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbok.2.1]⟩), hbd, hbok.2.1⟩
  have hwd : w.network = FatTree.dst := by simpa [hbd] using hwn
  rcases Array.mem_append.mp (mem_mainRib hw') with hwb | hwb
  · exact absurd (fv.base w hwb hwd) hvo
  · have hwb := (Array.mem_filter.mp hwb).1
    refine ⟨w, hwb, hwd, hall' w hwb hwd, ?_⟩
    rw [hmain, isActive_mainRib hw', Bool.or_true]

end FatTree.Plain.K20.Sol
