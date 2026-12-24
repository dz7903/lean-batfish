import experiments.fattree.runs.trial.Inv

/-! An update keeps the invariant. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] oIdx network

/-- What a router sends for the destination over a session: a route along a walk. -/
def ExpOk (k : Nat) (ks : RouterState) (s : Bgp.Session) (x : Route) : Prop :=
  ∃ a js, Shaped x a ∧ Walk k js ∧ a.asPath = pathL (k :: js) ∧ x.nextHop = .ip s.localIp ∧
    ((∃ r ∈ ks.bgpBest, r.network = dst ∧ a.asPath = #[AsSet.single (asNum k)] ++ r.asPath) ∨
      (k = oIdx ∧ js = []))

theorem shaped_of_shapedB {x : Route} {path : AsPath} {nh : Ip} (h : shapedB x path nh = true) :
    ∃ a, Shaped x a ∧ a.asPath = path ∧ x.nextHop = .ip nh := by
  unfold shapedB at h
  split at h
  · rename_i a ha
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hw, hl⟩, hc⟩, hp⟩, hg⟩, hpa⟩, hnh⟩, _⟩ := h
    exact ⟨a, ⟨ha, hw, hl, hc, hp, hg⟩, hpa, hnh⟩
  · cases h

/-- Exports of a route the sender holds as best path. -/
theorem export_best {i : Nat} {r : Router} {l : BgpLink} (hl : LFacts i r l)
    {ks : RouterState} {x0 x : Route} (hx0 : x0 ∈ ks.bgpBest) (hx0d : x0.network = dst)
    (hg : Good l.sender x0)
    (he : Bgp.exportRoute (network.routers[l.sender]!).config l.session.reverse x0 = .ok (some x)) :
    ExpOk l.sender ks l.session.reverse x := by
  obtain ⟨P, hP, hshape⟩ := hl.pol
  have hrev : l.session.reverse.isEbgp = true := hl.ebgp
  have hlas : l.session.reverse.localAs = asNum l.sender := hl.remoteAs
  unfold Good at hg
  split at hg
  · rename_i ho
    obtain ⟨a, ha, hpa, hc, _, hgen, _⟩ := origRoutes_facts hg
    obtain ⟨a', hs, hpath, _, hnh⟩ := exportRoute_shape ha hc he hrev hl.mode hl.sc hl.sx hP hshape hgen
    refine ⟨a', [], hs, ho, ?_, hnh, Or.inl ⟨x0, hx0, hx0d, ?_⟩⟩
    · rw [hpath, hpa, hlas]; rfl
    · rw [hpath, hlas, Route.asPath, ha]; rfl
  · obtain ⟨a, hs, _, l', hl', js, _, hw, hpa⟩ := hg
    obtain ⟨a', hs', hpath, _, hnh⟩ :=
      exportRoute_shape hs.bgp hs.comm he hrev hl.mode hl.sc hl.sx hP hshape hs.gen
    refine ⟨a', l'.sender :: js, hs', ⟨⟨l', hl', rfl⟩, hw⟩, ?_, hnh, Or.inl ⟨x0, hx0, hx0d, ?_⟩⟩
    · rw [hpath, hpa, hlas, pathL_cons l.sender]
    · rw [hpath, hlas, Route.asPath, hs.bgp]; rfl

/-- Every route a neighbor sends for the destination is along a walk. -/
theorem exports_ok (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    {i : Nat} (hi : i < network.size) {l : BgpLink} (hlm : l ∈ (network.routers[i]).bgpLinks)
    (hl : LFacts i network.routers[i] l) {k : Router}
    (hk : network.routers[l.sender]? = some k) {xs : Array Route}
    (hxs : k.exports (network.states Y l.sender) l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs)
    (hxd : x.network = dst) : ExpOk l.sender (network.states Y l.sender) l.session.reverse x := by
  have hkk : k = network.routers[l.sender]! := by
    rw [getElem!_eq hl.lt]; rw [Array.getElem?_eq_getElem hl.lt] at hk; cases hk; rfl
  subst hkk
  rw [states_eq Y hl.lt] at hxs ⊢
  have hinv := hY ⟨l.sender, hl.lt⟩
  obtain ⟨_, _, hbest, hmain⟩ := hinv
  have := exports_inBlock (block := fun q => q == dst)
    (U := (Y ⟨l.sender, hl.lt⟩).bgpBest ++ (Y ⟨l.sender, hl.lt⟩).main) hxs
    (fun y hy _ => Array.mem_append_left _ hy) (fun y hy _ => Array.mem_append_right _ hy)
    hl.addPath (by intro g hg; rw [hl.gen] at hg; simp at hg) hx (by simp [InBlock, hxd])
  obtain ⟨x0, hx0, hin, hor⟩ := this
  have hx0d : x0.network = dst := by simpa [InBlock] using hin
  -- the best paths of the sender, or its main RIB routes
  have hcase : x0 ∈ (Y ⟨l.sender, hl.lt⟩).bgpBest ∨
      (l.sender = oIdx ∧ x0 ∈ (network.routers[l.sender]!).base) := by
    rcases Array.mem_append.mp hx0 with h | h
    · exact Or.inl h
    · have := hmain x0 h hx0d
      simp only at this
      split at this
      · exact Or.inr ⟨‹_›, this⟩
      · exact Or.inl this
  rcases hcase with hb | ⟨ho, hb⟩
  · have hg := hbest x0 hb hx0d
    rcases hor with he | ⟨hnb, _⟩
    · exact export_best hl hb hx0d hg he
    · rw [isBgp_of_good hg] at hnb; cases hnb
  · rcases hor with he | ⟨_, he⟩
    · -- base routes of `edge0_0` have no BGP attributes: nothing exported
      exfalso
      obtain ⟨p, pol, hp, hpol, _, hall⟩ := oFactsR o_check
      have hb' : x0 ∈ oR.base := by
        have : network.routers[l.sender]! = oR := by
          rw [getElem!_eq hl.lt]; simp only [oR, ho]
        rw [this] at hb; exact hb
      have hnone := (hall x0 hb' hx0d).1
      unfold Bgp.exportRoute Bgp.preExport at he
      simp [hnone, pure, Except.pure] at he
    · have hchk := oMainExp_true
      unfold oMainExp at hchk
      simp only [List.all_eq_true, List.mem_range, Array.all_eq_true', Bool.or_eq_true,
        bne_iff_ne, ne_eq] at hchk
      have := hchk i hi l (by rw [getElem!_eq hi]; exact hlm)
      rcases this with h | h
      · exact absurd ho h
      · have hb' := h x0 (Array.mem_filter.mpr ⟨by rw [← ho]; exact hb, by simp [hx0d]⟩)
        rw [← ho] at hb'
        have he' : Bgp.exportMainRibRoute (network.routers[l.sender]!).config l.session.reverse x0
            (attrOf network.routers[l.sender]!) = .ok (some x) := he
        rw [he'] at hb'
        obtain ⟨a, hs, hpa, hnh⟩ := shaped_of_shapedB hb'
        refine ⟨a, [], hs, ho, ?_, hnh, Or.inr ⟨ho, rfl⟩⟩
        rw [hpa]; rfl

end FatTree.Plain.K40.Proof

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] oIdx network

theorem stepCheck_true : network.stepCheck = true := by native_decide

theorem cand_good (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    {i : Nat} (hi : i < network.size) {p : BgpProcess} (hp : (network.routers[i]).bgp = some p)
    {oldMain : Rib} {cands : Array Route}
    (hc : (network.routers[i]).bgpCandidates network.routers p (network.states Y)
      (network.states Y (network.routers[i]).index) oldMain #[] = .ok cands)
    {c : Route} (hcm : c ∈ cands) (hcd : c.network = dst) : Good i c := by
  have rf := rfacts hi
  have hold : network.states Y (network.routers[i]).index = Y ⟨i, hi⟩ := by
    rw [rf.index, states_eq Y hi]
  rw [hold] at hc
  rcases cands_from hc hcm with ⟨name, mech, pol, hmem, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hagg, hy⟩
  · have hxd : x.network = dst := by rw [← redistribute_network hred]; exact hcd
    have hmain := (hY ⟨i, hi⟩).2.2.2 x hx hxd
    by_cases ho : i = oIdx
    · subst ho
      unfold Good; rw [if_pos rfl, origRoutes_eq]
      simp only [if_pos rfl] at hmain
      rw [getElem!_eq hi] at hmain
      obtain ⟨p', hp', _, _, hind⟩ := rf.bgp
      rw [hp] at hp'; cases hp'
      simp only [bgpOrigination, rf.fromRib, if_true, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_origOf hp hpol hmain hxd hred
      · rw [hind] at hpol; cases hpol
    · simp only [if_neg ho] at hmain
      have hg := (hY ⟨i, hi⟩).2.2.1 x hmain hxd
      rw [redistribute_bgpRoute (isBgp_of_good hg)] at hred
      cases hred
  · rw [rf.ann] at ha; simp at ha
  · have hxd : x.network = dst := by rw [← (importRoute_network himp).1]; exact hcd
    have hlf := lfacts (rf.links l hl)
    obtain ⟨a, js, hs, hw, hpa, _, _⟩ := exports_ok Y hY hi hl hlf hk hxs hx hxd
    obtain ⟨hnc, a', hs', hpa', hlearn, hrecv, _, _⟩ := importRoute_shape himp hs hlf.imp hlf.ebgp
    by_cases ho : i = oIdx
    · exfalso
      have := walk_contains l.sender js hw
      rw [← hpa, ← ho, ← hlf.localAs, hnc] at this
      cases this
    · unfold Good; rw [if_neg ho]
      refine ⟨a', hs', hlearn, l, by rw [getElem!_eq hi]; exact hl, js, hrecv, hw, ?_⟩
      rw [hpa', hpa]
  · simp at ha
  · obtain ⟨p', hp', hagg', _, _⟩ := rf.bgp
    rw [hp] at hp'; cases hp'
    obtain ⟨g, hg, _⟩ := aggregateRoutes_network hagg c hy
    rw [hagg'] at hg; simp at hg

theorem allFwd_states (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    (k : Nat) : AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · intro y hy; simp [RouterState.routes] at hy

theorem stat_empty {r : Router} (h : r.conditionalStatics = #[]) {m : Rib} {stat : Array Route}
    (hs : r.activeStatics m = .ok stat) : stat = #[] := by
  unfold Router.activeStatics at hs
  rw [h] at hs
  simp [Router.collect, pure, Except.pure] at hs
  exact hs

theorem gens_empty {r : Router} (h : r.vrf.generatedRoutes = #[]) {m : Array Route} {gens : Array Route}
    (hs : r.generated m = .ok gens) : gens = #[] := by
  unfold Router.generated at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  exact hs

theorem ospf_empty {r : Router} (h : r.ospf = none) {X : Nat → RouterState} {old : RouterState}
    {res : Array Route × Array Route × Array Route × Array Route × Array Route}
    (hs : r.ospfStep X old = .ok res) : res.2.2.2.2 = #[] := by
  unfold Router.ospfStep at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  rw [← hs]

theorem isis_empty {net : Array Router} {r : Router} (h : r.isis = none) {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (hs : r.isisStep net X old = .ok res) : res.2.2 = #[] := by
  unfold Router.isisStep at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  rw [← hs]

theorem main_parts {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    (hmp : (Bgp.ribSettings p).multipath = false) {st : RouterState} {stat gens : Array Route}
    {ospfRes : Array Route × Array Route × Array Route × Array Route × Array Route}
    {isisRes : Array Route × Array Route × Array Route}
    (h1 : stat = #[]) (h2 : gens = #[]) (h3 : ospfRes.2.2.2.2 = #[]) (h4 : isisRes.2.2 = #[])
    (hmain : st.main = mainRib (r.base ++ stat ++ gens ++ ospfRes.2.2.2.2 ++ isisRes.2.2 ++
        (match r.bgp with
          | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
          | none => #[]).filter (!·.nonRouting)))
    {y : Route} (hy : y ∈ st.main) : y ∈ r.base ∨ (y ∈ st.bgpBest ∧ y.nonRouting = false) := by
  rw [hmain, h1, h2, h3, h4, hp] at hy
  have hy := mem_mainRib hy
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  simp only [hexp] at hy
  simp only [Array.append_empty, Array.mem_append, Array.mem_filter, Bool.not_eq_true'] at hy
  exact hy

theorem inv_update (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    (i : Fin network.size) : Inv i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_true i Y #[] (by simp)
  rw [heq]
  simp only [Fin.getElem_fin] at hst
  have rf := rfacts i.isLt
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
  obtain ⟨p, hp, hagg, hmp, hind⟩ := rf.bgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hgood : ∀ y, (y ∈ st.bgp ∨ y ∈ st.bgpBest) → y.network = dst → Good i y := by
    intro y hy hd
    have hres1 := congrArg Prod.fst hres
    have hres2 := congrArg Prod.snd hres
    simp only at hres1 hres2
    rw [hres1, hres2] at hy
    exact cand_good Y hY i.isLt hp hc (mem_selectBgp hy) hd
  refine ⟨?_, fun y hy hd => hgood y (Or.inl hy) hd, fun y hy hd => hgood y (Or.inr hy) hd, ?_⟩
  · have hf := fwd_true
    simp only [Array.all_eq_true'] at hf
    exact step_fwd hst (hf _ (Array.getElem_mem _)) (allFwd_states Y hY) (by simp)
  · intro y hy hd
    rw [getElem!_eq i.isLt]
    have hb := rf.base
    revert hmain hstat hgens hospf hisis hp hb rf
    generalize network.routers[(i : Nat)] = r
    intro rf hospf hisis hstat hgens hmain hp hb
    have hy := main_parts hp hmp (stat_empty rf.stat hstat) (gens_empty rf.gens hgens)
      (ospf_empty rf.ospf hospf) (isis_empty rf.isis hisis) hmain hy
    by_cases ho : (i : Nat) = oIdx
    · simp only [if_pos ho]
      rcases hy with hy | ⟨hy, hnr⟩
      · exact hy
      · exfalso
        have hg := hgood y (Or.inr hy) hd
        unfold Good at hg; rw [if_pos ho] at hg
        obtain ⟨_, _, _, _, hnr', _⟩ := origRoutes_facts hg
        rw [hnr'] at hnr; cases hnr
    · simp only [if_neg ho]
      rcases hy with hy | ⟨hy, _⟩
      · exact absurd hd (hb ho y hy)
      · exact hy

end FatTree.Plain.K40.Proof
