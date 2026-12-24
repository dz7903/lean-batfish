import experiments.fattree.runs.trial.Graph

/-!
# The verification conditions of the CB-graph
-/

namespace FatTree.Plain.K4.CB

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Reasoning

/-! ## Base routes -/

/-- A routing base route of distance and metric 0 is in the main RIB after any step. -/
theorem base_in_main {r : Router} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : r.step network.routers X x = .ok st) {b : Route} (hb : b ∈ r.base)
    (hnr : b.nonRouting = false) (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ st.main := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  rw [hmain]
  refine mem_mainRib_of_min (by simp [hb]) hnr fun y _ _ _ => ?_
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The CB-roots `conn`. -/
theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, hu⟩ := update_step v Y hx
  rw [hu]
  obtain ⟨-, -, -, -, -, -, hl, -, -⟩ := shape v
  refine ⟨fun l hlv => ?_, fun hv => ?_⟩
  · have hres := (hl l hlv).2.2.2
    simp only [resolvesB, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      at hres
    obtain ⟨i, hi, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩⟩ := hres
    have hmem := base_in_main hst (Array.getElem_mem hi) hnr ha hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    rw [hmain] at hmem ⊢
    exact resolvable_mainRib hmem hnf (network.routers[v].base[i].network.len.isLt) hnet
  · have ho := origin_ok
    simp only [originB] at ho
    have hvo : v = originFin := Fin.ext hv
    subst hvo
    rw [show network.routers[origin]? = some network.routers[originFin] from getElem?_fin originFin] at ho
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨hcb, -⟩, hnr⟩, ha⟩, hm⟩, -⟩, -⟩ := ho
    exact base_in_main hst (by simpa using hcb) hnr ha hm

/-! ## Selection -/

/-- The candidates of a step of router `v`. -/
theorem step_cands {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    ∃ p cands, network.routers[v].bgp = some p ∧
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands ∧
      (st.bgp, st.bgpBest) =
        selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands := by
  obtain ⟨hidx, -, -, -, -, ⟨p, hp, -⟩, -, -, -⟩ := shape v
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hidx, states_fin] at hbgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, cands, hp, hc, hsel⟩

/-- The candidates fit `U v`. -/
theorem cands_fit {v : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {x : Input} (hx : FatTree.Quiet network v x) {p : BgpProcess}
    (hp : network.routers[v].bgp = some p) {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) x = .ok cands) :
    Every (Fits blk (U v)) cands := by
  obtain ⟨hidx, -, -, -, -, -, -, -, hbc⟩ := shape v
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hbc
  have := bgpCandidates_block (U := U) (menu := menu) hp hc hbc.2 (by rw [hidx]; exact hY v)
    (by simp [FatTree.Quiet] at hx; simp [hx]) (fun l _ => inv_states hY _)
  rwa [hidx] at this

/-- When a good route is a candidate, the best paths for `dst` are good, and there is one. -/
theorem best_good {v : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {x : Input} (hx : FatTree.Quiet network v x) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hS : ∀ p cands, network.routers[v].bgp = some p →
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands →
      ∃ s ∈ cands, s.network = FatTree.dst ∧ s ∈ G v) :
    (∀ b ∈ st.bgpBest, blk b.network = true → b ∈ G v) ∧
      ∃ b ∈ st.bgpBest, b.network = FatTree.dst ∧ b ∈ G v := by
  obtain ⟨p, cands, hp, hc, hsel⟩ := step_cands hst
  obtain ⟨-, -, -, -, -, ⟨p', hp', -, hnp, -⟩, -, -, -⟩ := shape v
  rw [hp] at hp'; cases hp'
  have hfit := cands_fit hY hx hp hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by rw [← hsel]
  obtain ⟨s, hs, hsn, hsG⟩ := hS p cands hp hc
  have hdom := dom v
  simp only [domB, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq, Array.contains_iff_mem] at hdom
  have hgood : ∀ y ∈ st.bgpBest, y.network = FatTree.dst → y ∈ G v := by
    rw [hbest]
    refine selectBgp_dominant (S := fun y => y ∈ G v) ⟨s, hs, hsn, hsG⟩ ?_
    intro c hcm hcn hcG s' hs'm hs'n hs'G igp arr
    have hcU := hfit c hcm (by simp [InBlock, blk_iff, hcn])
    rcases hdom c hcU with (h | h) | h
    · simp [hcn, blk] at h
    · exact absurd h hcG
    · obtain ⟨h1, h2⟩ := h s' hs'G
      have hloc : ∀ a b : Route, ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
          (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
          (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal) = true := by
        intro a b; simp [hnp]
      rw [Bgp.comparePreference_eq_prefCmp _ igp arr c s' (hloc c s') (by omega),
        Bgp.comparePreference_eq_prefCmp _ igp arr s' c (hloc s' c) (by omega)]
      exact ⟨h1, h2⟩
  refine ⟨fun b hb hbb => hgood b hb (blk_iff.mp hbb), ?_⟩
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hs
  rw [← hbest] at hb
  rw [hsn] at hbn
  exact ⟨b, hb, hbn, hgood b hb hbn⟩

/-- At a router other than the origin, with good best paths, the main RIB's routes for `dst`
are good and the good best paths are active. -/
theorem main_good {v : Fin network.size} (hv : v.val ≠ origin) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {x : Input} {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hbest : ∀ b ∈ st.bgpBest, blk b.network = true → b ∈ G v) :
    Every (Fits blk (G v)) st.main ∧
      ∀ b ∈ st.bgpBest, b.network = FatTree.dst → (Rib.ofRoutes st.main).isActive b = true := by
  obtain ⟨-, -, -, -, -, ⟨p, hp, hmp, -, -⟩, -, -, hbc⟩ := shape v
  have ht := transit v hv
  simp only [transitB, getElem?_fin, Bool.and_eq_true, Array.all_eq_true', Bool.not_eq_true',
    Array.contains_iff_mem] at ht
  obtain ⟨⟨hbase, -⟩, hG⟩ := ht
  obtain ⟨others, hoth, hmain⟩ := step_main_block hst hbc (Array.all_eq_true'.mpr hbase)
    (inv_states hY _) (fun l _ => inv_states hY _) (fun l _ => inv_states hY _)
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hp] at hmain
  simp only [] at hmain
  rw [hexp] at hmain
  refine ⟨?_, fun b hb hbn => ?_⟩
  · rw [hmain]
    refine Every.mainRib ?_
    simp only [Every.append]
    exact ⟨Every.fits hoth, Every.filter fun y hy hin => hbest y hy hin⟩
  · have hbG := hbest b hb (blk_iff.mpr hbn)
    have hnr : b.nonRouting = false := (hG b hbG).1
    rw [hmain]
    refine isActive_mainRib (mem_mainRib_of_min ?_ hnr fun y hy hyn _ => ?_)
    · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩)
    · rcases Array.mem_append.mp hy with hy | hy
      · exact absurd (by simp [InBlock, blk_iff, hyn, hbn]) (hoth y hy)
      · have hyG := hbest y (Array.mem_filter.mp hy).1 (blk_iff.mpr (hyn.trans hbn))
        exact (hG y hyG).2 b hbG

/-! ## What a router receives -/

theorem G_sub_U {k : Nat} {r : Route} (h : r ∈ G k) : r ∈ U k := (Array.mem_filter.mp h).1

theorem G_sub_Gm {k : Nat} {r : Route} (h : r ∈ G k) : r ∈ Gm k := by
  unfold Gm; split
  · exact G_sub_U h
  · exact h

theorem links_facts (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    (∀ y ∈ recvFrom network network.routers[v] l (U l.sender),
      y.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp)) ∧
    (dist l.sender + 1 = dist v.val →
      (∀ y ∈ recvFrom network network.routers[v] l (Gm l.sender), y ∈ G v) ∧
      ∀ k, network.routers[l.sender]? = some k → ∀ r ∈ G l.sender, ∃ e z,
        Bgp.exportRoute k.config l.session.reverse r = .ok (some e) ∧
        Bgp.importRoute network.routers[v].config l.session e = .ok (some z) ∧
        z ∈ G v ∧ z.nextHop = .ip l.session.remoteIp) := by
  have h := links v
  simp only [linksB, getElem?_fin, Array.all_eq_true', Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq, Array.contains_iff_mem] at h
  obtain ⟨hrf, hd⟩ := h l hl
  refine ⟨hrf, fun hdist => ?_⟩
  rcases hd with hd | ⟨hGm, hex⟩
  · exact absurd hdist hd
  refine ⟨hGm, fun k hk r hr => ?_⟩
  rw [hk] at hex
  simp only [Array.all_eq_true'] at hex
  have := hex r hr
  split at this
  · rename_i e he
    split at this
    · rename_i z hz
      simp only [Bool.and_eq_true, Array.contains_iff_mem, beq_iff_eq] at this
      exact ⟨e, z, he, hz, this.1, this.2⟩
    · cases this
  · cases this

theorem gen_outside (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true := by
  obtain ⟨-, -, -, -, -, -, hls, -, hbc⟩ := shape v
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at hbc
  have h := hbc.2.2 l hl
  have hlt := (hls l hl).1
  rw [Array.getElem?_eq_getElem (show l.sender < network.routers.size by
    have := size_eq; simp only [Network.size] at this; omega)] at h
  simp only [Bool.and_eq_true, Array.all_eq_true'] at h
  exact h.1.2

theorem sender_lt (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size := by
  have := ((shape v).2.2.2.2.2.2.1 l hl).1
  have h := size_eq
  omega

theorem sender_some (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    network.routers[l.sender]? = some network.routers[(⟨l.sender, sender_lt v hl⟩ : Fin network.size)] :=
  getElem?_fin ⟨l.sender, sender_lt v hl⟩

/-- A candidate with the source of a route received over link `l` from a converged router `u`
one hop closer to the origin is good. -/
theorem cand_good {u v : Fin network.size} (hv : v.val ≠ origin) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hls : l.sender = u.val)
    (hdist : dist u.val + 1 = dist v.val) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {x : Input} (hx : FatTree.Quiet network v x)
    (hQu : Every (Fits blk (G u)) (Y u).bgpBest ∧ Every (Fits blk (Gm u)) (Y u).main)
    {p : BgpProcess} (hp : network.routers[v].bgp = some p) {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) x = .ok cands)
    {z : Route} (hz : z ∈ recvFrom network network.routers[v] l (U l.sender))
    (hzn : z.network = FatTree.dst)
    {y : Route} (hy : y ∈ cands) (hyz : sourceKey y = sourceKey z) : y ∈ G v := by
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyz; simp only [sourceKey] at this; rw [this, hzn]
  obtain ⟨-, -, -, hann, -, ⟨p', hp', -, -, hagg⟩, hlinks, hinj, -⟩ := shape v
  rw [hp] at hp'; cases hp'
  have ht := transit v hv
  simp only [transitB, getElem?_fin, Bool.and_eq_true, Array.all_eq_true'] at ht
  rcases bgpCandidates_from hc hy with ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, _⟩ |
      ⟨l', hl', k', hk', xs', hxs', x', hx', himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hyys⟩
  · -- originated: only BGP routes for `dst` reach the main RIB, and they are not redistributed
    have hx0n : x0.network = FatTree.dst := (redistribute_network hred).symm.trans hyn
    have hx0U := (Every.ofKeeps (hY v)).1 x0 hx0 (by simp [InBlock, blk_iff, hx0n])
    rw [redistribute_bgpRoute (ht.1.2 x0 hx0U)] at hred
    cases hred
  · rw [hann] at ha; simp at ha
  · have hx'n : x'.network = FatTree.dst := (importRoute_network himp).1.symm.trans hyn
    have hx'in : InBlock blk x' := by simp [InBlock, blk_iff, hx'n]
    have hk'' := sender_some v hl'
    rw [hk''] at hk'; cases hk'
    have hgen := gen_outside v hl'
    have hadd := ((hlinks l' hl').2.2.1)
    rw [states_lt Y (sender_lt v hl')] at hxs'
    by_cases hsame : l'.sender = u.val
    · -- from the converged router `u`: good
      have hu : (⟨l'.sender, sender_lt v hl'⟩ : Fin network.size) = u := Fin.ext hsame
      rw [hu] at hxs'
      obtain ⟨x0, hx0, hx0in, hex⟩ := exports_inBlock hxs'
        (fun r hr hin => G_sub_Gm (hQu.1 r hr hin)) hQu.2 hadd hgen hx' hx'in
      have hrecv := mem_recvFrom (sender_some v hl') (S := Gm l'.sender)
        (by rw [hsame]; exact hx0) hx0in (by rw [hu]; exact hex) himp
      exact ((links_facts v hl').2 (by rw [hsame]; exact hdist)).1 y hrecv
    · -- from another router: another source
      exfalso
      obtain ⟨x0, hx0, hx0in, hex⟩ := exports_inBlock hxs'
        (Every.ofKeeps (hY _)).2.2.1 (Every.ofKeeps (hY _)).1 hadd hgen hx' hx'in
      have hrecv := mem_recvFrom (sender_some v hl') (S := U l'.sender) hx0 hx0in hex himp
      have h1 := (links_facts v hl').1 y hrecv
      have h2 := (links_facts v hl).1 z hz
      have := congrArg (fun k => k.2.1) hyz
      simp only [sourceKey] at this
      rw [this, h2] at h1
      simp only [Option.some.injEq, ReceivedFrom.ip.injEq] at h1
      exact hsame ((hinj l' hl' l hl h1.symm).trans hls)
  · simp [FatTree.Quiet] at hx; rw [hx] at ha; simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyys
    rw [hagg] at ha; simp at ha

/-! ## The CB-edges -/

theorem edge_update (e : Edge network.size Idx) (he : e ∈ edgesL) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Quiet network e.dst x) (hY : ∀ w, Inv w (Y w))
    (hQ : Q e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, Q e.dst j (Y e.dst)) :
    Q e.dst e.concl (network.system.update e.dst Y x) := by
  obtain ⟨l, hl, hls, hdist, hprem, hown', hconcl⟩ := mem_edgesL he
  rw [hprem] at hQ
  rw [hconcl]
  have hconn : Q e.dst .conn (Y e.dst) := hown .conn (by rw [hown']; simp)
  have hv : e.dst.val ≠ origin := by
    intro h; rw [h] at hdist; revert hdist; generalize e.src.val = k; intro hdist
    simp only [dist, origin] at hdist; rw [show distTable.getD 12 0 = 0 from rfl] at hdist; omega
  obtain ⟨⟨r, hr, hrn, hadv⟩, hbG, hmG⟩ := hQ
  obtain ⟨st, hst, hu⟩ := update_step e.dst Y hx
  rw [hu]
  have hbest := best_good hY hx hst fun p cands hp hc => by
    have hrG : r ∈ G e.src := hbG r hr (by simp [InBlock, blk_iff, hrn])
    have hk := sender_some e.dst hl
    have hfin : (⟨l.sender, sender_lt e.dst hl⟩ : Fin network.size) = e.src := Fin.ext hls
    rw [hfin] at hk
    obtain ⟨e', z, he', hz, -, hznh⟩ := ((links_facts e.dst hl).2 (by rw [hls]; exact hdist)).2 _ hk
      r (by rw [hls]; exact hrG)
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
    have hxs' := hxs
    rw [states_lt Y (sender_lt e.dst hl), hfin] at hxs'
    obtain ⟨-, -, -, -, -, ⟨pu, hpu, -⟩, -, -, -⟩ := shape e.src
    have hlk := (shape e.dst).2.2.2.2.2.2.1 l hl
    have he'xs := exports_mem' hxs' hpu hlk.2.2.1 hr hadv he'
    have hres : resolvedIn (Rib.ofRoutes (Y e.dst).main) z = true := by
      unfold resolvedIn; rw [hznh]; simp [hconn.1 l hl]
    obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e' he'xs z hz hres
    have hzr : z ∈ recvFrom network network.routers[e.dst] l (U l.sender) :=
      mem_recvFrom hk (by rw [hls]; exact G_sub_U hrG) (blk_iff.mpr hrn) (Or.inl he') hz
    have hzn : z.network = FatTree.dst :=
      (importRoute_network hz).1.trans ((exportRoute_network he').1.trans hrn)
    have hyn : y.network = FatTree.dst := by
      have := congrArg Prod.fst hyz; simp only [sourceKey] at this; rw [this, hzn]
    exact ⟨y, hy, hyn, cand_good hv hl hls hdist hY hx ⟨hbG, hmG⟩ hp hc hzr hzn hy hyz⟩
  obtain ⟨hgood, b, hb, hbn, -⟩ := hbest
  obtain ⟨hmain, hact⟩ := main_good hv hY hst hgood
  refine ⟨⟨b, hb, hbn, Or.inl (hact b hb hbn)⟩, fun y hy hin => hgood y hy hin, ?_⟩
  unfold Gm; rw [if_neg hv]; exact hmain

/-! ## The CB-root at the origin -/

theorem origin_update (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network originFin x) (hY : ∀ w, Inv w (Y w))
    (hown : Q originFin .conn (Y originFin)) :
    Q originFin .route (network.system.update originFin Y x) := by
  have hconn : connRoute ∈ (Y originFin).main := hown.2 rfl
  have ho := origin_ok
  simp only [originB] at ho
  rw [show network.routers[origin]? = some network.routers[originFin] from getElem?_fin originFin]
    at ho
  simp only [Bool.and_eq_true] at ho
  obtain ⟨⟨-, hself⟩, ho⟩ := ho
  obtain ⟨st, hst, hu⟩ := update_step originFin Y hx
  rw [hu]
  have hbest := best_good hY hx hst fun p cands hp hc => by
    rw [hp] at ho
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨⟨name, mech⟩, hnm, hy0⟩, hall⟩ := ho
    have hcands := hc
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horig, hc⟩ := bind_ok hc
    obtain ⟨announced, hannd, hc⟩ := bind_ok hc
    obtain ⟨received, hrecv, hc⟩ := bind_ok hc
    obtain ⟨external, hextl, hc⟩ := bind_ok hc
    obtain ⟨aggs, haggs, hc⟩ := bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    -- `edge0_0` originates a route for `dst` from its connected route
    simp only [] at hy0
    split at hy0
    · rename_i pol hpol
      split at hy0
      · rename_i y0 hred
        have hnm' : (name, mech) ∈ (if network.routers[originFin].config.exportBgpFromBgpRib then
            [(p.redistributionPolicy, OriginMechanism.redistribute),
              (p.independentNetworkPolicy, OriginMechanism.network)]
            else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
          simpa [bgpOrigination] using hnm
        obtain ⟨zs, hzs⟩ := collect_each horig hnm'
        have hzs' := hzs
        simp only [hpol] at hzs'
        have hy0o : y0 ∈ originated := by
          refine collect_mem horig hnm' hzs ?_
          simp only [hpol] at hzs
          refine collect_mem hzs (Array.mem_toList_iff.mpr hconn) (zs := #[y0]) ?_ (by simp)
          erw [hred]; rfl
        obtain ⟨y1, hy1, hy1n⟩ := localBest_cover (p := p) hy0o
        obtain ⟨y2, hy2, hy21⟩ := evictSameSource_source (rs := localBest p originated ++
          (announced ++ received ++ external).filter (fun x => match x.nextHop with
            | .ip nh => x.protocol == .aggregate || Bgp.resolvable (Rib.ofRoutes (Y originFin).main) nh
            | _ => true) ++ aggs)
          (x := y1) (by simp [hy1])
        have hy2 : y2 ∈ cands := by rw [← hc]; exact hy2
        have hy1b : blk y1.network = true := by rw [hy1n]; exact hy0
        -- `y1` is originated from a route of the main RIB
        obtain ⟨⟨name', mech'⟩, hnm1, zs1, hzs1, hy1z⟩ := mem_collect horig (mem_localBest hy1)
        simp only [] at hzs1
        split at hzs1
        · simp [pure, Except.pure] at hzs1; subst hzs1; simp at hy1z
        · rename_i pol' hpol'
          obtain ⟨x1, hx1, ws, hws, hy1w⟩ := mem_collect hzs1 hy1z
          have hred1 := mem_ret_toArray hws hy1w
          have hx1b : blk x1.network = true := by rw [← redistribute_network hred1]; exact hy1b
          have hx1U := (Every.ofKeeps (hY originFin)).1 x1 (Array.mem_toList_iff.mp hx1) hx1b
          have hy2n : y2.network = y1.network := by
            have := congrArg Prod.fst hy21; simpa [sourceKey] using this
          have hy2U := cands_fit hY hx hp hcands y2 hy2 (by show blk y2.network = true; rw [hy2n]; exact hy1b)
          have hnm1' : (name', mech') ∈ bgpOrigination network.routers[originFin].config p := by
            simpa [bgpOrigination] using hnm1
          have h := hall (name', mech') hnm1'
          simp only [hpol', Array.all_eq_true'] at h
          have h := h x1 hx1U
          rw [hred1] at h
          simp only [Bool.or_eq_true, Bool.not_eq_true', Array.all_eq_true', bne_iff_ne, ne_eq,
            Array.contains_iff_mem] at h
          rcases h with h | h
          · rw [h] at hy1b; cases hy1b
          · rcases h y2 hy2U with h | h
            · exact absurd (by simpa [srcKey, sourceKey] using hy21) h
            · exact ⟨y2, hy2, hy2n.trans hy1n |>.trans (blk_iff.mp hy0), h⟩
      · cases hy0
    · cases hy0
  obtain ⟨hgood, b, hb, hbn, hbG⟩ := hbest
  obtain ⟨-, -, -, -, hexp, -, -, -, -⟩ := shape originFin
  simp only [Array.all_eq_true', beq_iff_eq] at hself
  refine ⟨⟨b, hb, hbn, Or.inr ⟨hexp, hself b hbG⟩⟩, fun y hy hin => hgood y hy hin, ?_⟩
  have := (Every.ofKeeps (step_inv hx hY hst)).1
  have h : (originFin : Nat) = origin := rfl
  unfold Gm; rw [if_pos h]; exact this

end FatTree.Plain.K4.CB
