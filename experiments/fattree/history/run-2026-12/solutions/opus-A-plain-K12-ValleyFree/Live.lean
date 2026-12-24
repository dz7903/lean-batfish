import experiments.fattree.runs.trial.Step

/-! Routers select shortest paths: one update. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

variable {N : Network} {d : Array Nat} {u : Array (List Nat)}

theorem mem_set!_or {acc : Array Route} {i : Nat} {r y : Route} (hy : y ∈ acc) (hi : i < acc.size) :
    y ∈ acc.set! i r ∨ acc[i] = y := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij; right; rfl
  · left
    apply Array.mem_iff_getElem.mpr
    refine ⟨j, by simpa using hj, ?_⟩
    simp only [Array.set!]
    exact Array.getElem_setIfInBounds_ne hj hij

theorem mem_set!_self {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size) :
    r ∈ acc.set! i r := by
  apply Array.mem_iff_getElem.mpr
  exact ⟨i, by simpa using hi, by simp [Array.set!]⟩

theorem foldl_networks {f : Array Route → Route → Array Route}
    (hf : ∀ acc r, (∃ y ∈ f acc r, y.network = r.network) ∧
      ∀ z ∈ acc, ∃ y ∈ f acc r, y.network = z.network) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ z ∈ l, ∃ y ∈ l.foldl f acc, y.network = z.network) ∧
      (∀ z ∈ acc, ∃ y ∈ l.foldl f acc, y.network = z.network) := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨by simp, fun z hz => ⟨z, hz, rfl⟩⟩
  | cons r rest ih =>
    intro acc
    simp only [List.foldl_cons]
    obtain ⟨hr, hmono⟩ := hf acc r
    obtain ⟨ih1, ih2⟩ := ih (f acc r)
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · obtain ⟨y, hy, hyn⟩ := hr
        obtain ⟨y', hy', hyn'⟩ := ih2 y hy
        exact ⟨y', hy', hyn'.trans hyn⟩
      · exact ih1 z hz
    · obtain ⟨y, hy, hyn⟩ := hmono z hz
      obtain ⟨y', hy', hyn'⟩ := ih2 y hy
      exact ⟨y', hy', hyn'.trans hyn⟩

/-- `localBest` keeps a route for each network it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_networks ?_ rs.toList #[]).1 x (Array.mem_toList_iff.mpr hx)
  intro acc r
  simp only []
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · refine ⟨⟨r, mem_set!_self hlt, rfl⟩, fun z hz => ?_⟩
      rcases mem_set!_or (r := r) hz hlt with h' | h'
      · exact ⟨z, h', rfl⟩
      · exact ⟨r, mem_set!_self hlt, by rw [← h', hpi.1]⟩
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hpi.1⟩, fun z hz => ⟨z, hz, rfl⟩⟩

/-- A route the router redistributes through its redistribution policy gives a candidate for
its network. -/
theorem cand_of_redist {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hrib : r.config.exportBgpFromBgpRib = true) {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol) {x : Route}
    (hx : x ∈ old.main) {y0 : Route}
    (hred : Bgp.redistribute r.config p pol .redistribute x = .ok (some y0)) :
    ∃ y ∈ cands, y.network = y0.network := by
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
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hy0 : y0 ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    refine collect_mem hzs' (Array.mem_toList_iff.mpr hx) (zs := #[y0]) ?_ (by simp)
    simp [hred, bind, Except.bind, pure, Except.pure]
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network p hy0
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, ?_⟩
  have : y2.network = y1.network := congrArg Prod.fst hy2k
  rw [this, hy1n]

/-- Router `i` selects a route for the destination, and only routes whose AS path is as long
as its distance to the origin. -/
def Best (N : Network) (d : Array Nat) (i : Fin N.size) (x : RouterState) : Prop :=
  (∃ y ∈ x.bgpBest, y.network = dst) ∧ ∀ y ∈ x.bgpBest, y.network = dst → y.asPath.size = d[i.val]!

theorem bgpBest_of_sel {p : BgpProcess} {main : Rib} {old : RouterState} {cands : Array Route}
    {st : RouterState} (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) main old.bgp cands)
    {y : Route} (hy : y ∈ (selectBgp (Bgp.ribSettings p) main old.bgp cands).2) : y ∈ st.bgpBest := by
  rw [← hsel] at hy; exact hy

theorem step_best_origin (h : allB N d u = true) (i : Fin N.size) (hio : i.val = origin)
    (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N k (Y k)) (hm : MainOK N i (Y i))
    {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) :
    Best N d i st := by
  obtain ⟨p, cands, hp, hc, hsel, _⟩ := step_structure h i Y hst
  have hinv := step_inv h i Y hY hst
  have hr := routerOk h i
  refine ⟨?_, fun y hy hyd => ?_⟩
  · obtain ⟨c, hcm, hcd⟩ := hm.2 hio
    have hcb := ((hY i).2.1 c hcm hcd).1 hio
    obtain ⟨p'', ho⟩ := origin_router h i hio
    have hpp : p'' = p := by have := ho.bgp; rw [hp] at this; cases this; rfl
    have ho' : OriginOk N N.routers[i] p := hpp ▸ ho
    have hs := (ho'.base c hcb hcd).2.2.2.2
    unfold redistSome at hs
    split at hs
    · cases hs
    · rename_i pol hpol
      split at hs
      · rename_i y0 hred
        obtain ⟨y, hy, hyn⟩ := cand_of_redist hc hr.rib hpol hcm hred
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
        refine ⟨b, bgpBest_of_sel hsel hb, ?_⟩
        rw [hbn, hyn, redistribute_network hred, hcd]
      · cases hs
  · obtain ⟨a, ha, _, _, _, hor, _⟩ := hinv.1 y hy hyd
    rw [hio] at hor ⊢
    rw [asPath_eq ha, (hor rfl).2.2, (allB_parts h).2.1]
    rfl

theorem G_single : ∀ (l : List AsSet) (i : Nat), G N i l → ∀ s ∈ l, s.confederation = false := by
  intro l
  induction l with
  | nil => intro _ _ s hs; cases hs
  | cons s rest ih =>
    intro i hg s' hs'
    obtain ⟨l, _, hs, hg⟩ := hg
    rcases List.mem_cons.mp hs' with rfl | hs'
    · rw [hs]; rfl
    · exact ih l.sender hg s' hs'

theorem G_len {p : AsPath} {i : Nat} (hg : G N i p.toList) : AsPath.length p = p.size := by
  unfold AsPath.length
  rw [Array.filter_eq_self.mpr]
  intro s hs
  simp [G_single p.toList i hg s (Array.mem_toList_iff.mpr hs)]

theorem prefCmp_shorter {a b : Route} {aa ba : BgpAttrs} (ha : a.bgp = some aa)
    (hb : b.bgp = some ba) (hw : aa.weight = ba.weight) (hlp : aa.localPreference = ba.localPreference)
    (hpr : a.protocol = b.protocol) (hlen : aa.asPath.length < ba.asPath.length) :
    Bgp.prefCmp a b > 0 ∧ Bgp.prefCmp b a < 0 := by
  unfold Bgp.prefCmp
  simp only [ha, hb, Option.getD_some, hw, hlp, hpr]
  have h1 : Bgp.cmpLower aa.asPath.length ba.asPath.length = 1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher]; omega
  have h2 : Bgp.cmpLower ba.asPath.length aa.asPath.length = -1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher]; omega
  rw [h1, h2]
  simp [Bgp.cmpHigher]

/-- A non-origin router's candidates for the destination are learned from its neighbors' best
paths. -/
theorem cand_recv (h : allB N d u = true) (i : Fin N.size) (hio : i.val ≠ origin)
    (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N k (Y k)) {p : BgpProcess} {cands : Array Route}
    (hc : N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
      .ok cands) (hp : N.routers[i].bgp = some p) {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    ∃ l ∈ N.routers[i].bgpLinks, ∃ hlt : l.sender < N.size, ∃ r ∈ (Y ⟨l.sender, hlt⟩).bgpBest,
      Learned l.session.reverse l.session r y := by
  have hr := routerOk h i
  obtain ⟨p', hp', hagg, _⟩ := hr.bgp
  rw [hp] at hp'; cases hp'
  rcases cand_cases hc hr.rib hr.ann hagg hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨l, hl, k, hk, xs, hxs, x, hxx, himp⟩
  · have hxn : x.network = dst := by rw [← redistribute_network hred]; exact hyd
    have hxb := ((hY i).2.1 x hx hxn).2 hio
    rw [redistribute_bgpRoute hxb] at hred
    cases hred
  · obtain ⟨hlt, r, hr', L⟩ := recv_learned h i Y hl hk hxs hxx himp
    exact ⟨l, hl, hlt, r, hr', L⟩

set_option maxHeartbeats 1000000 in
/-- **A router next to a router that selects shortest paths selects shortest paths.** -/
theorem step_best (h : allB N d u = true) (i : Fin N.size) (hio : i.val ≠ origin)
    (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N k (Y k)) (hm : MainOK N i (Y i))
    {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hlt : l.sender < N.size)
    (htight : d[i.val]! = d[l.sender]! + 1) (hb : Best N d ⟨l.sender, hlt⟩ (Y ⟨l.sender, hlt⟩))
    {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) :
    Best N d i st := by
  obtain ⟨p, cands, hp, hc, hsel, _⟩ := step_structure h i Y hst
  have hok := linkOk h (lt180 h i) (by rw [links_eq]; exact hl)
  have hparts := allB_parts h
  -- The neighbor's best path, and what it sends.
  obtain ⟨r, hr, hrd⟩ := hb.1
  obtain ⟨a, ha, hga, hca, _⟩ := (hY ⟨l.sender, hlt⟩).1 r hr hrd
  have hlen : a.asPath.toList.length = d[l.sender]! := by
    rw [Array.length_toList, ← asPath_eq ha]; exact hb.2 r hr hrd
  obtain ⟨_, hel⟩ := G_tight h _ l.sender hok.lt hga hlen
  have hi180 := lt180 h i
  have hloop : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ a.asPath)
      l.session.localAs = false := by
    apply containsAs_false
    intro s hs
    simp only [Array.toList_append, List.cons_append, List.nil_append, List.mem_cons] at hs
    rw [hok.las]
    rcases hs with rfl | hs
    · refine ⟨asnT N l.sender, by simp [Bgp.Session.reverse, hok.ras], fun he => ?_⟩
      have := hparts.2.2.2.2.1 _ _ hok.lt hi180 he
      rw [this] at htight; omega
    · obtain ⟨m, hm180, rfl, hdm⟩ := hel s (by simpa using hs)
      refine ⟨asnT N m, rfl, fun he => ?_⟩
      have := hparts.2.2.2.2.1 _ _ hm180 hi180 he
      rw [this] at hdm; omega
  have hk : N.routers[l.sender]? = some N.routers[(⟨l.sender, hlt⟩ : Fin N.size)] :=
    Array.getElem?_eq_getElem hlt
  obtain ⟨x, hexp, z, himp⟩ := learned_exists (hok.plainExport hk) hok.ebgp hok.impPol ha hca hloop
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨pk, hpk, _⟩ := (routerOk h ⟨l.sender, hlt⟩).bgp
  have hx : x ∈ xs := exports_mem' hxs hpk hok.addp hok.adv
    (by rw [states_eq Y hlt]; exact hr) hexp
  have Lz := learned_form (hok.plainExport hk) hok.ebgp hok.impPol hexp himp
  have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
    unfold resolvedIn; rw [Lz.nextHop]
    simp [Bgp.Session.reverse, hm.1 l hl]
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs x hx z himp hres
  have hy'd : y'.network = dst := by
    have := congrArg (·.1) hkey
    simp only [sourceKey] at this
    rw [this, Lz.network, hrd]
  -- The candidate from the same neighbor is as long as the distance.
  have hy'S : y'.asPath.size = d[i.val]! := by
    obtain ⟨l', hl', hlt', r'', hr'', L'⟩ := cand_recv h i hio Y hY hc hp hy' hy'd
    obtain ⟨ya', hya', hpath', _, _, _, hrf', _⟩ := L'.attrs
    obtain ⟨za, hza, _, _, _, _, hrfz, _⟩ := Lz.attrs
    have hkey2 := congrArg (·.2.1) hkey
    simp only [sourceKey, hya', hza, Option.map_some, hrf', hrfz, Option.some.injEq,
      ReceivedFrom.ip.injEq] at hkey2
    have hsend : l'.sender = l.sender :=
      (hparts.2.2.2.1 i.val hi180).2.2.2.1 l' (by rw [links_eq]; exact hl') l
        (by rw [links_eq]; exact hl) hkey2
    have hj : (⟨l'.sender, hlt'⟩ : Fin N.size) = ⟨l.sender, hlt⟩ := Fin.ext hsend
    rw [hj] at hr''
    have := hb.2 r'' hr'' (by rw [← L'.network]; exact hy'd)
    rw [asPath_eq hya', hpath']
    simp [this, htight, Nat.add_comm]
  have hsel2 : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
    rw [← hsel]
  refine ⟨?_, fun y hy hyd => ?_⟩
  · obtain ⟨b, hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy'
    exact ⟨b, by rw [hsel2]; exact hb', by rw [hbn, hy'd]⟩
  · rw [hsel2] at hy
    refine selectBgp_dominant (S := fun y => y.asPath.size = d[i.val]!) ⟨y', hy', hy'd, hy'S⟩
      ?_ y hy hyd
    intro c hcc hcd hcS s hs hsd hsS igp arr
    obtain ⟨ca, hca', hcg, _, _, _, hcno⟩ := cand_good h i Y hY hp hc hcc hcd
    obtain ⟨sa, hsa', hsg, _, _, _, hsno⟩ := cand_good h i Y hY hp hc hs hsd
    obtain ⟨_, hcp, hcw, hclp, hcm⟩ := hcno hio
    obtain ⟨_, hsp, hsw, hslp, hsm⟩ := hsno hio
    have hcd' := G_dist h _ _ hi180 hcg
    simp only [Array.length_toList] at hcd'
    have hcS' : ca.asPath.size ≠ d[i.val]! := by rw [← asPath_eq hca']; exact hcS
    have hsS' : sa.asPath.size = d[i.val]! := by rw [← asPath_eq hsa']; exact hsS
    have hlt2 : sa.asPath.length < ca.asPath.length := by
      rw [G_len hcg, G_len hsg]; omega
    obtain ⟨h1, h2⟩ := prefCmp_shorter hsa' hca' (by rw [hsw, hcw]) (by rw [hslp, hclp])
      (by rw [hsp, hcp]) hlt2
    exact Bgp.beats_of_prefCmp _ (by simp [hsa', BgpAttrs.isTrackableLocal, hsm])
      (by simp [hca', BgpAttrs.isTrackableLocal, hcm]) h2 h1 igp arr

end FatTree.Plain.K12.Trial
