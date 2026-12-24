import experiments.fattree.runs.trial.Origin

/-! The CB-edges: a neighbor's best route for the destination reaches the router. -/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

/-- `exports_mem`, for any best path the router keeps for export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s || (Rib.ofRoutes ks.main).isActive r) = true)
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · simp only [hkeep, if_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem f_dst_bgp : ∀ v : Fin network.size, v.val ≠ origin →
    (network.routers[v].bgp.map fun p => (Bgp.ribSettings p).multipath) = some false := by
  native_decide

theorem f_dst_base : ∀ v : Fin network.size, v.val ≠ origin →
    network.routers[v].base.all (outsideB blockD ·.network) = true := by native_decide

theorem f_dst_U : ∀ v : Fin network.size, v.val ≠ origin → ∀ y ∈ UD v.val,
    blockD y.network = true → y.protocol ≠ .connected ∧
      (y.nonRouting = false ∨ y.bgp.map (·.receivedFrom) = some .self) := by native_decide

theorem f_src : ∀ u : Fin network.size, network.routers[u].bgp.isSome = true ∧
    network.routers[u].config.exportBgpFromBgpRib = true := by native_decide

theorem f_noAdd : ∀ v : Fin network.size, ∀ l ∈ network.routers[v].bgpLinks,
    l.session.reverse.additionalPaths = false := by native_decide

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ u v : Fin network.size, edgeOk u.val v.val = true ∧
      e = { src := u, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  unfold edges at he
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
  obtain ⟨v, u, hu⟩ := he
  split at hu
  · rename_i h; cases hu; exact ⟨u, v, h, rfl⟩
  · cases hu

theorem edgeOk_spec {u : Fin network.size} {v : Fin network.size} (h : edgeOk u.val v.val = true) :
    v.val ≠ origin ∧ ∃ l ∈ network.routers[v].bgpLinks, l.sender = u.val ∧ linkOk v.val l = true := by
  unfold edgeOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Array.getElem?_eq_getElem v.isLt] at h2
  simp only [Option.map_some, Option.getD_some, Array.any_eq_true', Bool.and_eq_true,
    beq_iff_eq] at h2
  obtain ⟨l, hl, hs, hok⟩ := h2
  exact ⟨l, hl, hs, hok⟩

theorem linkOk_spec {v : Nat} {l : BgpLink} (h : linkOk v l = true) {k r : Router}
    (hk : network.routers[l.sender]? = some k) (hr : network.routers[v]? = some r)
    {x : Route} (hx : x ∈ UD l.sender) (hxb : blockD x.network = true)
    (hxc : x.protocol ≠ .connected) :
    ∃ e z, Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) ∧ blockD z.network = true ∧
      nhOk v z = true := by
  unfold linkOk at h
  rw [hk, hr] at h
  simp only [Array.all_eq_true'] at h
  have h := h x hx
  simp only [hxb, Bool.not_true, Bool.false_or, decide_eq_true_eq, hxc, decide_false] at h
  split at h
  · rename_i e he
    split at h
    · rename_i z hz
      simp only [Bool.and_eq_true] at h
      exact ⟨e, z, optRoute_some he, optRoute_some hz, h.1, h.2⟩
    · cases h
  · cases h

theorem blockD_iff {p : Prefix} : blockD p = true ↔ p = FatTree.dst := by simp [blockD]

theorem edge_sel {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    {u v : Fin network.size} (huv : edgeOk u.val v.val = true) (hsrc : Q u .sel (Y u))
    (hown : Q v .conn (Y v)) : Q v .sel (network.system.update v Y #[]) := by
  obtain ⟨hv, l, hl, hlu, hlok⟩ := edgeOk_spec huv
  obtain ⟨r, hr, hrn, hrc, hrk⟩ := hsrc
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  have hinv := inv_step hY hst
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [states_self] at hbgp
  obtain ⟨p, hp, hmulti⟩ := Option.map_eq_some_iff.mp (f_dst_bgp v hv)
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hlu, Array.getElem?_eq_getElem u.isLt]; rfl
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu : network.states Y l.sender = Y u := by
    rw [hlu]; simp [Network.states, u.isLt]
  have hxs' := hxs
  rw [hsu] at hxs'
  have hrb : blockD r.network = true := blockD_iff.mpr hrn
  have hrU := memD_best (hY u) hr hrb
  rw [← hlu] at hrU
  obtain ⟨e, z, he, hz, hzb, hnh⟩ := linkOk_spec hlok hk (Array.getElem?_eq_getElem v.isLt) hrU hrb hrc
  obtain ⟨hpu, hexp⟩ := f_src u
  obtain ⟨pu, hpu'⟩ := Option.isSome_iff_exists.mp hpu
  have hkeep : (l.session.reverse.advertiseInactive ||
      (network.routers[u].config.exportBgpFromBgpRib &&
        (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r pu.clientToClientReflection l.session.reverse ||
      (Rib.ofRoutes (Y u).main).isActive r) = true := by
    rcases hrk with h | h
    · simp [h]
    · have hexp2 : network.routers[u.val].config.exportBgpFromBgpRib = true := hexp
      rw [h]; simp [hexp2]
  have hex := exports_mem' hxs' hpu' (f_noAdd v l hl) hr hkeep he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    unfold nhOk at hnh
    split
    · rename_i nh hnhz
      rw [hnhz] at hnh
      simp only [decide_eq_true_eq] at hnh
      simp [hown nh hnh]
    · rfl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hex z hz hres
  have hyn : y.network = FatTree.dst := (congrArg Prod.fst hyk).trans (blockD_iff.mp hzb)
  have hbest : st.bgpBest =
      (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 :=
    congrArg Prod.snd hsel
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  rw [hyn] at hbn
  have hbU := memD_best hinv hb (blockD_iff.mpr hbn)
  obtain ⟨hbc, hbr | hbs⟩ := f_dst_U v hv b hbU (blockD_iff.mpr hbn)
  · obtain ⟨others, hoth, hmain⟩ := step_main_block (menu := menu0) hst (f_blockD v) (f_dst_base v hv)
      (states_keeps hY _).1 (fun l _ => (states_keeps hY _).1) (fun l _ => (states_keeps hY _).1)
    have hexp' : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      unfold exposed; simp [hmulti]
    simp only [hp, hexp'] at hmain
    obtain ⟨y', hy', hy'n⟩ : ∃ y' ∈ st.main, y'.network = b.network := by
      rw [hmain]
      exact mainRib_nonempty ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbr]⟩),
        rfl, hbr⟩
    have hy'm := hy'
    rw [hmain] at hy'm
    rcases Array.mem_append.mp (mem_mainRib hy'm) with ho | hf
    · exact absurd (show blockD y'.network = true by rw [hy'n]; exact blockD_iff.mpr hbn) (hoth y' ho)
    · have hy'b := (Array.mem_filter.mp hf).1
      have hy'U := memD_best hinv hy'b (blockD_iff.mpr (hy'n.trans hbn))
      refine ⟨y', hy'b, hy'n.trans hbn, (f_dst_U v hv y' hy'U (blockD_iff.mpr (hy'n.trans hbn))).1,
        Or.inl ?_⟩
      rw [hmain]
      exact isActive_mainRib hy'm
  · exact ⟨b, hb, hbn, hbc, Or.inr hbs⟩

end FatTree.Irregular.K4.Trial
