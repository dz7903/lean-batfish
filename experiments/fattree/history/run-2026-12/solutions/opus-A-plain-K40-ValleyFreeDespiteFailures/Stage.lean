import experiments.fattree.runs.trial.Step

/-! One update along a shortest path: the router selects shortest routes. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] oIdx network

/-- A router sends the export of each of its best paths, over a session advertising inactive
routes without add-path. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hadv : s.advertiseInactive = true) {e : Route}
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem importRoute_some {c : Configuration} {s : Bgp.Session} {x : Route} {a : BgpAttrs}
    (hb : x.bgp = some a) (hnc : Bgp.AsPath.containsAs a.asPath s.localAs = false)
    {nh : Ip} (hnh : x.nextHop = .ip nh) (hpol : s.localEnd.af.importPolicy = none) :
    ∃ z, Bgp.importRoute c s x = .ok (some z) := by
  unfold Bgp.importRoute
  simp [hb, hnc, hpol, Route.nextHopIp?, hnh, pure, Except.pure, bind, Except.bind]

theorem walk_nodes : ∀ (js : List Nat) (k : Nat), Walk k js → k < network.size →
    ∀ j ∈ k :: js, j < network.size ∧ dist j ≤ js.length := by
  intro js
  induction js with
  | nil =>
    intro k hw hk j hj
    simp only [Walk] at hw
    simp only [List.mem_singleton] at hj
    subst hj
    refine ⟨hk, ?_⟩
    rw [hw, dist_o]; simp
  | cons j' js ih =>
    intro k hw hk j hj
    obtain ⟨⟨l, hl, hs⟩, hw'⟩ := hw
    rw [getElem!_eq hk] at hl
    have hlf := lfacts ((rfacts hk).links l hl)
    subst hs
    have ih' := ih l.sender hw' hlf.lt
    rcases List.mem_cons.mp hj with rfl | hj
    · refine ⟨hk, ?_⟩
      have := (ih' l.sender (List.mem_cons_self ..)).2
      have := hlf.hdist
      simp only [List.length_cons]; omega
    · have := ih' j hj
      simp only [List.length_cons]; exact ⟨this.1, by omega⟩

theorem pathL_size (js : List Nat) : (pathL js).size = js.length := by simp [pathL]

theorem pathL_length (js : List Nat) : (pathL js).length = js.length := by
  induction js with
  | nil => simp [pathL, AsPath.length]
  | cons j js ih =>
    rw [pathL_cons]
    simp only [AsPath.length, Array.filter_append, Array.size_append] at ih ⊢
    rw [ih]; simp [AsSet.single]; omega

theorem asInj_fact {i j : Nat} (hi : i < network.size) (hj : j < network.size)
    (h : asNum i = asNum j) : i = j := by
  have hc := asInj_true
  unfold asInj at hc
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  rcases hc i hi j hj with h1 | h1
  · exact h1.symm
  · exfalso; apply h1
    simp [hi, hj, h]

theorem contains_pathL {a : Nat} : ∀ js : List Nat,
    Bgp.AsPath.containsAs (pathL js) a = true → ∃ j ∈ js, asNum j = a := by
  intro js
  induction js with
  | nil => intro h; simp [pathL, Bgp.AsPath.containsAs] at h
  | cons j js ih =>
    intro h
    rw [pathL_cons] at h
    simp only [Bgp.AsPath.containsAs, Array.any_append, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨j, List.mem_cons_self .., ?_⟩
      have : a = asNum j := by simpa [Bgp.AsSet.contains, AsSet.single] using h
      exact this.symm
    · obtain ⟨j', hj, he⟩ := ih h
      exact ⟨j', List.mem_cons_of_mem _ hj, he⟩

theorem not_contains_of_nodes {i : Nat} (hi : i < network.size) {js : List Nat}
    (h : ∀ j ∈ js, j < network.size ∧ j ≠ i) :
    Bgp.AsPath.containsAs (pathL js) (asNum i) = false := by
  cases hc : Bgp.AsPath.containsAs (pathL js) (asNum i)
  · rfl
  · obtain ⟨j, hj, he⟩ := contains_pathL js hc
    exact absurd (asInj_fact (h j hj).1 hi he) (h j hj).2

end FatTree.Plain.K40.Proof

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] oIdx network

/-- The router selects routes for the destination, all as long as its distance. -/
def Stage (i : Nat) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r.network = dst) ∧ ∀ r ∈ x.bgpBest, r.network = dst → r.asPath.length = dist i

theorem getD_asPath (r : Route) : (r.bgp.getD {}).asPath = r.asPath := by
  cases h : r.bgp <;> simp [Route.asPath, h]

theorem good_attrs {k : Nat} {r : Route} (h : Good k r) :
    ∃ a, r.bgp = some a ∧ a.communities = {} ∧ r.generated = false := by
  unfold Good at h
  split at h
  · obtain ⟨a, ha, _, hc, _, hg, _⟩ := origRoutes_facts h
    exact ⟨a, ha, hc, hg⟩
  · obtain ⟨a, hs, _⟩ := h
    exact ⟨a, hs.bgp, hs.comm, hs.gen⟩

/-- A learned route is at least as long as the router's distance. -/
theorem good_len {i : Nat} (hi : i < network.size) (ho : i ≠ oIdx) {r : Route} (h : Good i r) :
    dist i ≤ r.asPath.length ∧ ∃ a, Shaped r a ∧ a.originMechanism = .learned := by
  unfold Good at h
  rw [if_neg ho] at h
  obtain ⟨a, hs, hlearn, l, hl, js, _, hw, hpa⟩ := h
  rw [getElem!_eq hi] at hl
  have hlf := lfacts ((rfacts hi).links l hl)
  have := (walk_nodes js l.sender hw hlf.lt l.sender (List.mem_cons_self ..)).2
  refine ⟨?_, a, hs, hlearn⟩
  rw [Route.asPath, hs.bgp]
  simp only [Option.map_some, Option.getD_some]
  rw [hpa, pathL_length]
  have := hlf.hdist
  simp only [List.length_cons]; omega

theorem prefCmp_len {c s : Route} {ac as : BgpAttrs} (hc : Shaped c ac) (hs : Shaped s as)
    (hlt : as.asPath.length < ac.asPath.length) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  unfold Bgp.prefCmp
  simp [hc.bgp, hs.bgp, hc.weight, hs.weight, hc.lp, hs.lp, hc.proto, hs.proto, Bgp.cmpHigher,
    Bgp.cmpLower, Bgp.aggregatePreference, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)]

theorem cand_src (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    {i : Nat} (hi : i < network.size) (ho : i ≠ oIdx) {p : BgpProcess}
    (hp : (network.routers[i]).bgp = some p) {oldMain : Rib} {cands : Array Route}
    (hc : (network.routers[i]).bgpCandidates network.routers p (network.states Y)
      (network.states Y (network.routers[i]).index) oldMain #[] = .ok cands)
    {c : Route} (hcm : c ∈ cands) (hcd : c.network = dst) :
    ∃ l ∈ (network.routers[i]).bgpLinks, ∃ a, Shaped c a ∧ a.receivedFrom = .ip l.session.remoteIp ∧
      ((∃ r ∈ (network.states Y l.sender).bgpBest, r.network = dst ∧
          a.asPath = #[AsSet.single (asNum l.sender)] ++ r.asPath) ∨
        (l.sender = oIdx ∧ a.asPath = #[AsSet.single (asNum oIdx)])) := by
  have rf := rfacts hi
  have hold : network.states Y (network.routers[i]).index = Y ⟨i, hi⟩ := by
    rw [rf.index, states_eq Y hi]
  rw [hold] at hc
  rcases cands_from hc hcm with ⟨name, mech, pol, hmem, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hagg, hy⟩
  · exfalso
    have hxd : x.network = dst := by rw [← redistribute_network hred]; exact hcd
    have hmain := (hY ⟨i, hi⟩).2.2.2 x hx hxd
    simp only [if_neg ho] at hmain
    have hg := (hY ⟨i, hi⟩).2.2.1 x hmain hxd
    rw [redistribute_bgpRoute (isBgp_of_good hg)] at hred
    cases hred
  · rw [rf.ann] at ha; simp at ha
  · have hxd : x.network = dst := by rw [← (importRoute_network himp).1]; exact hcd
    have hlf := lfacts (rf.links l hl)
    obtain ⟨a, js, hs, hw, hpa, _, hsrc⟩ := exports_ok Y hY hi hl hlf hk hxs hx hxd
    obtain ⟨_, a', hs', hpa', _, hrecv, _, _⟩ := importRoute_shape himp hs hlf.imp hlf.ebgp
    refine ⟨l, hl, a', hs', hrecv, ?_⟩
    rcases hsrc with ⟨r, hr, hrd, hra⟩ | ⟨hko, hjs⟩
    · exact Or.inl ⟨r, hr, hrd, by rw [hpa', hra]⟩
    · refine Or.inr ⟨hko, ?_⟩
      rw [hpa', hpa, hjs, hko]; rfl
  · simp at ha
  · obtain ⟨p', hp', hagg', _, _⟩ := rf.bgp
    rw [hp] at hp'; cases hp'
    obtain ⟨g, hg, _⟩ := aggregateRoutes_network hagg c hy
    rw [hagg'] at hg; simp at hg

end FatTree.Plain.K40.Proof

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] oIdx network

theorem good_of_inv (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    (k : Nat) {r : Route} (hr : r ∈ (network.states Y k).bgpBest) (hd : r.network = dst) : Good k r := by
  unfold Network.states at hr
  split at hr
  · exact (hY _).2.2.1 r hr hd
  · simp at hr

/-- **One update along a shortest path.** -/
theorem stage_update (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    (i : Fin network.size) (ho : (i : Nat) ≠ oIdx) {l : BgpLink}
    (hl : l ∈ (network.routers[(i : Nat)]).bgpLinks) (hd : dist i = dist l.sender + 1)
    (hconn : Bgp.resolvable (Rib.ofRoutes (Y i).main) l.session.remoteIp = true)
    (hk : Stage l.sender (network.states Y l.sender)) : Stage i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_true i Y #[] (by simp)
  rw [heq]
  simp only [Fin.getElem_fin] at hst
  have rf := rfacts i.isLt
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _, _, _⟩ := rf.bgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest := congrArg Prod.snd hres
  simp only at hbest
  have hlf := lfacts (rf.links l hl)
  have hold : network.states Y (network.routers[(i : Nat)]).index = Y i := by
    rw [rf.index, states_eq Y i.isLt]
  -- the shortest route the neighbor sends
  obtain ⟨⟨r, hr, hrd⟩, hall⟩ := hk
  have hg := good_of_inv Y hY l.sender hr hrd
  obtain ⟨a, hb, hcomm, hgen⟩ := good_attrs hg
  obtain ⟨P, hP, hshape⟩ := hlf.pol
  have hrev : l.session.reverse.isEbgp = true := hlf.ebgp
  have hlas : l.session.reverse.localAs = asNum l.sender := hlf.remoteAs
  obtain ⟨pre, _, hex⟩ := exportRoute_some (c := (network.routers[l.sender]!).config)
    (s := l.session.reverse) (r := r) hb hrev hlf.mode hcomm hP hshape
  obtain ⟨a', hs', hpath, hxn, hnh⟩ :=
    exportRoute_shape hb hcomm hex hrev hlf.mode hlf.sc hlf.sx hP hshape hgen
  have hk' : network.routers[l.sender]? = some network.routers[l.sender]! := by
    rw [getElem!_eq hlf.lt, Array.getElem?_eq_getElem hlf.lt]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk'
  have rfk := rfacts hlf.lt
  obtain ⟨pk, hpk, _⟩ := rfk.bgp
  rw [← getElem!_eq hlf.lt] at hpk
  have hxm := exports_mem' hxs hpk hlf.addPath hr hlf.adv hex
  -- the route is not refused as a loop
  have hrlen := hall r hr hrd
  have hnc : Bgp.AsPath.containsAs a'.asPath l.session.localAs = false := by
    rw [hlf.localAs, hpath]
    unfold Good at hg
    split at hg
    · rename_i hko
      obtain ⟨a0, ha0, hpa0, _⟩ := origRoutes_facts hg
      rw [hb] at ha0; cases ha0
      rw [hpa0, hlas]
      have : #[AsSet.single (asNum l.sender)] ++ (#[] : AsPath) = pathL [l.sender] := rfl
      rw [this]
      refine not_contains_of_nodes i.isLt fun j hj => ?_
      simp only [List.mem_singleton] at hj
      subst hj
      exact ⟨hlf.lt, fun h => by rw [h] at hd; omega⟩
    · obtain ⟨a0, hs0, _, l', hl', js, _, hw, hpa0⟩ := hg
      rw [hs0.bgp] at hb; cases hb
      rw [hpa0, hlas, ← pathL_cons]
      rw [getElem!_eq hlf.lt] at hl'
      have hw' : Walk l.sender (l'.sender :: js) := ⟨⟨l', by rw [getElem!_eq hlf.lt]; exact hl', rfl⟩, hw⟩
      have hn := walk_nodes _ _ hw' hlf.lt
      have hlen : (l'.sender :: js).length = dist l.sender := by
        rw [Route.asPath, hs0.bgp] at hrlen
        simp only [Option.map_some, Option.getD_some] at hrlen
        rw [hpa0, pathL_length] at hrlen; exact hrlen
      refine not_contains_of_nodes i.isLt fun j hj => ⟨(hn j hj).1, fun h => ?_⟩
      have := (hn j hj).2
      rw [h] at this; omega
  obtain ⟨z, hz⟩ := importRoute_some (c := (network.routers[(i : Nat)]).config) hs'.bgp hnc hnh hlf.imp
  obtain ⟨_, az, hsz, _, _, hrecvz, hzn, hnhz⟩ := importRoute_shape hz hs' hlf.imp hlf.ebgp
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y (network.routers[(i : Nat)]).index).main) z = true := by
    have hip : ∀ x : Route, x.nextHop = .ip l.session.reverse.localIp →
        x.nextHopIp?.getD Ip.zero = l.session.remoteIp := fun x h => by
      simp only [Route.nextHopIp?, h, Option.getD_some]; rfl
    unfold resolvedIn
    rw [hnhz, hip _ hnh, hold]
    simp only [hconn, Bool.or_true]
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk' xs hxs _ hxm z hz hres'
  simp only [sourceKey, Prod.mk.injEq] at hkey
  obtain ⟨hkey1, hkey2, _⟩ := hkey
  have hyd : y.network = dst := by rw [hkey1, hzn, hxn, hrd]
  obtain ⟨l', hl', ay, hsy, hrecvy, hsrcy⟩ := cand_src Y hY i.isLt ho hp hc hy hyd
  have hsame : l'.sender = l.sender := by
    rw [hsy.bgp, hsz.bgp] at hkey2
    simp only [Option.map_some, Option.some.injEq, hrecvy, hrecvz, NextHop.ip.injEq] at hkey2
    have : l'.session.remoteIp = l.session.remoteIp := by injection hkey2
    exact hlf.uniq l' hl' this
  have hlen1 : ∀ q : AsPath, AsPath.length (#[AsSet.single (asNum l.sender)] ++ q) = AsPath.length q + 1 := by
    intro q; simp [AsPath.length, AsSet.single, Array.filter_append]; omega
  have hSy : (y.bgp.getD {}).asPath.length = dist i := by
    rw [getD_asPath, Route.asPath, hsy.bgp]
    simp only [Option.map_some, Option.getD_some]
    rcases hsrcy with ⟨r', hr', hr'd, hpa'⟩ | ⟨hso, hpa'⟩
    · rw [hsame] at hr' hpa'
      rw [hpa', hlen1, hall r' hr' hr'd, hd]
    · rw [hpa']
      rw [hsame] at hso
      rw [hd, hso, dist_o]; rfl
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[(i : Nat)].index).main)
    (old := (network.states Y network.routers[(i : Nat)].index).bgp) (cands := cands) (p := dst)
    (S := fun c => (c.bgp.getD {}).asPath.length = dist i) ⟨y, hy, hyd, hSy⟩ (by
      intro c hcm hcd hnS s hsm hsd hSs igp arr
      obtain ⟨hlc, ac, hsc, hlc2⟩ := good_len i.isLt ho (cand_good Y hY i.isLt hp hc hcm hcd)
      obtain ⟨_, as, hss, hls2⟩ := good_len i.isLt ho (cand_good Y hY i.isLt hp hc hsm hsd)
      simp only [getD_asPath] at hnS hSs
      rw [Route.asPath, hsc.bgp] at hlc hnS
      rw [Route.asPath, hss.bgp] at hSs
      simp only [Option.map_some, Option.getD_some] at hlc hnS hSs
      obtain ⟨h1, h2⟩ := prefCmp_len hsc hss (by omega)
      exact Bgp.beats_of_prefCmp _ (by simp [hss.bgp, BgpAttrs.isTrackableLocal, hls2])
        (by simp [hsc.bgp, BgpAttrs.isTrackableLocal, hlc2]) h1 h2 igp arr)
  refine ⟨?_, fun r0 hr0 hr0d => ?_⟩
  · obtain ⟨b, hb, hbd⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (network.states Y network.routers[(i : Nat)].index).main)
      (old := (network.states Y network.routers[(i : Nat)].index).bgp) hy
    exact ⟨b, by rw [hbest]; exact hb, by rw [hbd, hyd]⟩
  · rw [hbest] at hr0
    have := hdom r0 hr0 hr0d
    simp only [getD_asPath] at this
    exact this

end FatTree.Plain.K40.Proof
