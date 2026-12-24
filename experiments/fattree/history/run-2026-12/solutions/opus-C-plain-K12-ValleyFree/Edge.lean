import experiments.fattree.runs.trial.EdgeFacts
import experiments.fattree.runs.trial.Dominance

/-! # The CB-edges: a router reaches its distance once a neighbor one closer has -/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 2000000 in
theorem exportFromRib (i : Fin network.size) :
    (network.routers[i.val]'i.isLt).config.exportBgpFromBgpRib = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ := facts_parts i
  generalize hr : (network.routers[i.val]'i.isLt) = r at *
  cases hp : r.bgp with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have h2 := h.2
    unfold bgpOrigination at h2
    cases hc : r.config.exportBgpFromBgpRib
    · rw [hc] at h2; simp [originList] at h2
    · rfl

set_option maxHeartbeats 2000000 in
theorem bgp_some (i : Fin network.size) :
    ∃ p, (network.routers[i.val]'i.isLt).bgp = some p ∧ p.aggregates.isEmpty = true ∧
      (Bgp.ribSettings p).multipath = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ := facts_parts i
  have hm := edge_facts i
  unfold edgeFactsOf at hm
  simp only [Bool.and_eq_true] at hm
  have hm := hm.2
  generalize hr : (network.routers[i.val]'i.isLt) = r at *
  cases hp : r.bgp with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [Bool.not_eq_true'] at hm
    exact ⟨p, rfl, h.1, hm⟩

theorem base_outside (i : Fin network.size) (hρ : role i ≠ .e00) :
    (network.routers[i.val]'i.isLt).base.all (outsideB blk ·.network) = true := by
  obtain ⟨-, h, -⟩ := facts_parts i
  apply Array.all_eq_true'.mpr
  intro y hy
  have := Array.all_eq_true'.mp h y hy
  simp only [outsideB]
  cases hb : blk y.network
  · rfl
  · rw [hb] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact absurd this.2 hρ

theorem states_eq (Y : network.system.States) (w : Fin network.size) :
    network.states Y w.val = Y w := by
  simp [Network.states, w.isLt]
  rfl

theorem len_of_learned {d : Nat} {re : Regex} {r : Route} (h : Learned d re r) : d ≤ len r := by
  obtain ⟨a, ha, -, -, -, -, -, -, -, -, hd, -⟩ := h
  simp [len, ha, hd]

theorem links_lt (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[i.val]'i.isLt).bgpLinks) : l.sender < network.size := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := facts_parts i
  have := Array.all_eq_true'.mp h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

theorem distinct_ip (i : Fin network.size) {l1 l2 : BgpLink}
    (h1 : l1 ∈ (network.routers[i.val]'i.isLt).bgpLinks)
    (h2 : l2 ∈ (network.routers[i.val]'i.isLt).bgpLinks)
    (hip : l1.session.remoteIp = l2.session.remoteIp) : l1.sender = l2.sender := by
  have hf := edge_facts i
  unfold edgeFactsOf at hf
  simp only [Bool.and_eq_true] at hf
  have := Array.all_eq_true'.mp (Array.all_eq_true'.mp hf.1.1.2 l1 h1) l2 h2
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with h | h
  · exact h
  · exact absurd hip h

set_option maxHeartbeats 4000000 in
/-- What a neighbor sends to `v` fits the interface, and what the neighbor `l` (one closer to
`edge0_0`) sends of its short routes is short. -/
theorem send_fits_edge (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[v.val]'v.isLt).bgpLinks)
    (hd : dist (role v) = dist (role l.sender) + 1)
    {l' : BgpLink} (hl' : l' ∈ (network.routers[v.val]'v.isLt).bgpLinks)
    {k : Router} (hk : network.routers[l'.sender]? = some k) {x : Route}
    (hx : P l'.sender x ∧ (l'.sender = l.sender → x.bgp = none ∨ len x ≤ dist (role l.sender)))
    (hin : InBlock blk x) :
    SendFitsP blk (fun c => Iface (role v) c ∧
      ((c.bgp.getD {}).receivedFrom = .ip l.session.remoteIp → len c ≤ dist (role v)))
      k l'.session.reverse (network.routers[v.val]'v.isLt).config l'.session x := by
  have hkc : k.config = configAt snapshot l'.sender := config_of_get? hk
  rw [config_eq v]
  have hn : x.network = FatTree.dst := inBlock_iff.mp hin
  refine @sendFitsP_of_main blk _ k (configAt snapshot l'.sender) (configAt snapshot v) l'.session x
    hkc ?_ ?_
  · cases hxb : x.bgp with
    | none => exact triple_bgp_none hxb
    | some a =>
      have hkeep := linksOk (keepSpec v l') (by rw [table_links]; exact keep_mem v hl') x
        (fun p hp => by cases hp; exact hn)
        (by simp only [table, Pre, keepSpec]; exact ⟨hx.1, a, hxb⟩)
      by_cases hsame : l'.sender = l.sender
      · have hd' : dist (role v) = dist (role l'.sender) + 1 := by rw [hsame]; exact hd
        have hlen : len x ≤ dist (role l'.sender) := by
          rcases hx.2 hsame with h | h
          · rw [hxb] at h; cases h
          · rw [hsame]; exact h
        have hdel := linksOk (deliverSpec v l') (by rw [table_links]; exact deliver_mem v hl' hd') x
          (fun p hp => by cases hp; exact hn)
          (by
            simp only [table, Pre, deliverSpec, ↓reduceIte, Bool.false_eq_true]
            refine ⟨hx.1, a, hxb, ?_⟩
            simp only [len, hxb, Option.getD_some] at hlen
            exact hlen)
        refine triple_weaken' hdel (fun o ho z hz => ?_) (fun _ _ => trivial)
        simp only [table, Post, deliverSpec, ↓reduceIte] at ho
        obtain ⟨z', hz', hI, -, a', ha', hlen', -⟩ := ho
        rw [hz] at hz'; cases hz'
        exact ⟨hI, fun _ => by simp only [len, ha', Option.getD_some]; exact hlen'⟩
      · refine triple_weaken' hkeep (fun o ho z hz => ?_) (fun _ _ => trivial)
        simp only [table, Post, keepSpec] at ho
        obtain ⟨hI, a', ha', -, hrf⟩ := ho z hz
        refine ⟨hI, fun hrf' => ?_⟩
        rw [ha', Option.getD_some, hrf] at hrf'
        injection hrf' with hip
        exact absurd (distinct_ip v hl' hl hip) hsame
  · intro hnb
    by_cases he : role l'.sender = .e00
    · have hx' : Iface .e00 x := he ▸ hx.1
      have hb : x.bgp = none := by
        cases hxb : x.bgp with
        | none => rfl
        | some a =>
          have := (hx'.2 a hxb).1
          simp [Route.isBgpRoute, hxb, this] at hnb
      obtain ⟨hg, hm⟩ := hx'.1 hb
      refine ⟨hg, ?_⟩
      have ht := linksOk (mainSpec v l') (by rw [table_links]; exact main_mem v hl' he) x
        (fun p hp => by cases hp; exact hn)
        (by simp only [table, Pre, mainSpec]; exact ⟨hb, hg, hm⟩)
      refine triple_weaken' ht (fun o ho z hz => ?_) (fun _ _ => trivial)
      simp only [table, Post, mainSpec] at ho
      obtain ⟨hI, a', ha', hlen', -⟩ := ho z hz
      exact ⟨hI, fun _ => by simp only [len, ha', Option.getD_some]; exact hlen' trivial⟩
    · rw [isBgp_of_learned he hx.1] at hnb
      cases hnb

set_option maxHeartbeats 4000000 in
/-- **A CB-edge**: over the link `l` of router `v` from a neighbor one closer to `edge0_0`, once
the neighbor selects a shortest route and `v`'s main RIB holds its connected routes, an update
of `v` selects a shortest route. -/
theorem edge_core (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[v.val]'v.isLt).bgpLinks) (hs : l.sender < network.size)
    (hd : dist (role v) = dist (role l.sender) + 1) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w))
    (hsrc : DstQ ⟨l.sender, hs⟩ (Y ⟨l.sender, hs⟩)) (hown : ConnQ v (Y v)) :
    DstQ v (network.system.update v Y x) := by
  let u : Fin network.size := ⟨l.sender, hs⟩
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  have hρv : role v ≠ .e00 := by intro h; rw [h] at hd; simp [dist] at hd
  have hidx := (facts_parts v).1
  have hc := blockRouter v
  have hbase := base_outside v hρv
  have hcv := config_eq v
  obtain ⟨p, hp, hagg, hmp⟩ := bgp_some v
  obtain ⟨pk, hpk, -, -⟩ := bgp_some u
  have hku := config_eq u
  have hexpu := exportFromRib u
  have hk : network.routers[l.sender]? = some (network.routers[u.val]'u.isLt) :=
    Array.getElem?_eq_getElem hs
  have hsv := states_eq Y v
  have hsu := states_eq Y u
  obtain ⟨hsm, hsb, ru, hru, hrun, ⟨au, hau⟩, hkeep⟩ := hsrc
  have hlen_u : len ru ≤ dist (role l.sender) := hsb ru hru hrun
  have hIu : Iface (role l.sender) ru := (Every.ofKeepsP (hY u)).2.2.1 ru hru (inBlock_iff.mpr hrun)
  -- The delivery condition of the link, by the solver (`linksOk`).
  have hvc := linksOk (deliverSpec v l) (by rw [table_links]; exact deliver_mem v hl hd) ru
    (fun p hp => by cases hp; exact hrun)
    (by
      simp only [table, Pre, deliverSpec, ↓reduceIte, Bool.false_eq_true]
      refine ⟨hIu, au, hau, ?_⟩
      simp only [len, hau, Option.getD_some] at hlen_u
      exact hlen_u)
  have ht : Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session ru) True
      (fun o => ∃ z, o = some z ∧ (Iface (role v) z ∧ z.nextHop = .ip l.session.remoteIp ∧
        ∃ a, z.bgp = some a ∧ a.asPath.length ≤ dist (role v) ∧ a.receivedFrom = .ip l.session.remoteIp))
      (fun _ => False) :=
    triple_weaken' hvc (fun o ho => by simpa [table, Post, deliverSpec] using ho)
      (fun m hm => by simp [table, Err, deliverSpec] at hm)
  obtain ⟨e, he, z, hz, hzI, hznh, az, hazb, hazl, hazr⟩ := through_of_triple ht
  -- The steps of the update.
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rw [hidx, hsv] at hbgp
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 :=
    congrArg Prod.snd hres
  -- The neighbor sends the route, `v` imports it, and its next hop resolves.
  obtain ⟨xs, hxs0⟩ := bgpCandidates_exports hcands hl hk
  have hxs := hxs0
  rw [hsu] at hxs
  have hap := hc.bgp.addPaths l hl _ hk
  have hexp : e ∈ xs := exports_mem' hxs hpk hap hru
    (by rcases hkeep with h | h; exact Or.inl h; exact Or.inr ⟨hexpu, h⟩) (by rw [hku]; exact he)
  have hresz : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [resolvable_of_conn v hown hl]
  obtain ⟨-, hmem⟩ := bgpCandidates_mem hcands
  obtain ⟨y, hy, hyz⟩ := hmem l hl _ hk xs hxs0 e hexp z (by rw [hcv]; exact hz) hresz
  -- Every candidate fits the interface, and the candidates from `l` are short.
  have hfit := bgpCandidates_fits (block := blk)
    (Q := fun c => Iface (role v) c ∧
      ((c.bgp.getD {}).receivedFrom = .ip l.session.remoteIp → len c ≤ dist (role v)))
    (Pold := P v)
    (Pk := fun w c => P w c ∧ (w = l.sender → c.bgp = none ∨ len c ≤ dist (role l.sender)))
    (M := M v) hcands hc.bgp.announcements (hc.bgp.aggregates p hp)
    (by
      intro name mech _ pol _ x' hx' _ y' hy'
      have hxb := isBgp_of_learned hρv (show Iface (role v) x' from hx')
      rw [redistribute_bgpRoute hxb] at hy'
      cases hy')
    (fun _ _ _ _ hM => hM.elim) hc.bgp.addPaths hc.bgp.generated
    (fun l' hl' k' hk' x' hx' hin' => send_fits_edge v hl hd hl' hk' hx' hin')
    (Every.ofKeepsP (hY v)).1
    (by intro a ha; have hx' : x = #[] := hx; rw [hx'] at ha; simp at ha)
    (by
      intro l' hl' r' hr' hin'
      refine ⟨(Every.ofKeepsP (states_inv hY l'.sender)).1 r' hr' hin', fun hsame => ?_⟩
      rw [hsame, hsu] at hr'
      exact hsm r' hr' (inBlock_iff.mp hin'))
    (by
      intro l' hl' r' hr' hin'
      refine ⟨(Every.ofKeepsP (states_inv hY l'.sender)).2.2.1 r' hr' hin', fun hsame => ?_⟩
      rw [hsame, hsu] at hr'
      exact Or.inr (hsb r' hr' (inBlock_iff.mp hin')))
  -- The candidate from `l` is short.
  have hzn : z.network = FatTree.dst := by
    rw [(LeanBatfish.Reasoning.importRoute_network hz).1, (LeanBatfish.Reasoning.exportRoute_network he).1, hrun]
  have hyk : y.network = z.network ∧ y.bgp.map (·.receivedFrom) = z.bgp.map (·.receivedFrom) := by
    unfold sourceKey at hyz
    simp only [Prod.mk.injEq] at hyz
    exact ⟨hyz.1, hyz.2.1⟩
  have hyn : y.network = FatTree.dst := hyk.1.trans hzn
  have hyQ := hfit y hy (inBlock_iff.mpr hyn)
  have hyS : len y ≤ dist (role v) := by
    apply hyQ.2
    have h2 := hyk.2
    rw [hazb] at h2
    cases hyb : y.bgp with
    | none => rw [hyb] at h2; cases h2
    | some ay =>
      rw [hyb] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      simp [h2, hazr]
  -- The best paths are short.
  have hselS : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → len b ≤ dist (role v) := by
    rw [hbest]
    exact selectBgp_dominant_of (C := Iface (role v)) (S := fun r => len r ≤ dist (role v))
      (fun c hc' hcn => (hfit c hc' (inBlock_iff.mpr hcn)).1)
      (fun c hcI => by
        have hl' : Learned (dist (role v)) (shape (role v)) c := by
          revert hcI; cases hrv : role v <;> intro hcI <;> first | exact absurd hrv hρv | exact hcI
        obtain ⟨a, ha, -, -, -, -, -, -, -, hmech, -⟩ := hl'
        simp [ha, hmech, BgpAttrs.isTrackableLocal])
      ⟨y, hy, hyn, hyS⟩ (dom_iface (role v) hρv)
  -- The main RIB: the only routes of the block it is offered are the best paths.
  have hold : KeepsBlockP blk (P (network.routers[v.val]'v.isLt).index)
      (network.states Y (network.routers[v.val]'v.isLt).index) := by
    rw [hidx]; exact states_inv hY _
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP (M := M) hst hc hbase hold
    (fun l' _ => states_inv hY _) (fun l' _ => states_inv hY _)
  rw [hp] at hmain
  simp only [] at hmain
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hexp] at hmain
  have hbestI : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → Iface (role v) b := by
    intro b hb hbn
    rw [hbest] at hb
    exact (hfit b (mem_selectBgp (Or.inr hb)) (inBlock_iff.mpr hbn)).1
  have hkey : ∀ b, Iface (role v) b → Rib.mainPreference b = (20, 0) := by
    intro b hbI
    have hl' : Learned (dist (role v)) (shape (role v)) b := by
      revert hbI; cases hrv : role v <;> intro hbI <;> first | exact absurd hrv hρv | exact hbI
    obtain ⟨a, -, -, -, -, ha, hm, -⟩ := hl'
    simp [Rib.mainPreference, ha, hm]
  refine ⟨?_, hselS, ?_⟩
  · intro r' hr' hrn
    rw [hmain] at hr'
    rcases Array.mem_append.mp (mem_mainRib hr') with h | h
    · exact absurd (inBlock_iff.mpr hrn) (hoth r' h)
    · exact Or.inr (hselS r' (Array.mem_filter.mp h).1 hrn)
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
    rw [← hbest] at hb
    rw [hyn] at hbn
    have hbI := hbestI b hb hbn
    have hl' : Learned (dist (role v)) (shape (role v)) b := by
      revert hbI; cases hrv : role v <;> intro hbI <;> first | exact absurd hrv hρv | exact hbI
    obtain ⟨a, ha, -, -, -, -, -, hnr, -⟩ := hl'
    refine ⟨b, hb, hbn, ⟨a, ha⟩, Or.inl ?_⟩
    have hbm : b ∈ st.main := by
      rw [hmain]
      refine mem_mainRib_of_best (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩))
        hnr ?_
      intro y' hy' hy'n _
      rcases Array.mem_append.mp hy' with h | h
      · exact absurd (inBlock_iff.mpr (hy'n.trans hbn)) (hoth y' h)
      · rw [hkey y' (hbestI y' (Array.mem_filter.mp h).1 (hy'n.trans hbn)), hkey b hbI]
        simp [Rib.morePreferred]
    rw [hmain] at hbm ⊢
    exact isActive_mainRib hbm

end FatTree.Plain.K12.Proof
