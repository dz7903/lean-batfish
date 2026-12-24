import experiments.fattree.runs.trial.Inv

/-!
# The CB-edges: a neighbor's selected route gets through
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
  IndexedCBGraph Std.WP LeanBatfish.Reasoning

/-- A router that advertises inactive routes sends the export of each best path. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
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

theorem edge_link (e : Edge n Bool) (he : e ∈ edges) : ∃ l ∈ network.routers[e.dst].bgpLinks,
    l.sender = e.src.val ∧ upDown (role e.src.val) (role e.dst.val) = true := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, hle⟩ := he
  split at hle
  · split at hle
    · cases hle
      exact ⟨l, Array.mem_toList_iff.mp hl, rfl, ‹_›⟩
    · cases hle
  · cases hle

theorem open_nextHop {v : Fin n} {x : Input} (hx : Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem role_pos_of_upDown {a b : Nat} (h : upDown a b = true) : b ≠ 0 := by
  unfold upDown at h
  intro hb; subst hb
  simp at h

theorem sel_edge' (e : Edge n Bool) (he : e ∈ edges) (Y : Fin n → RouterState) (x : Input)
    (hx : Open network e.dst x) (hY : ∀ w, KeepsBlockP blk (Iface (role w.val)) (Y w))
    (hsrc : ∃ r ∈ (Y e.src).bgpBest, r.network = FatTree.dst ∧ IfaceBgp (role e.src.val) r)
    (hown : ∀ l ∈ network.routers[e.dst].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes (Y e.dst).main) l.session.remoteIp = true) :
    ∃ r ∈ (network.system.update e.dst Y x).bgpBest, r.network = FatTree.dst ∧
      IfaceBgp (role e.dst.val) r := by
  obtain ⟨l, hl, hls, hud⟩ := edge_link e he
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok e.dst Y x (open_nextHop hx)
  have hinv := inv_update' e.dst Y x hY
  rw [hup] at hinv ⊢
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
  obtain ⟨p, hp, _⟩ := bgp_some e.dst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  obtain ⟨r, hr, hrn, hri⟩ := hsrc
  have hlt := sender_lt e.dst l hl
  have hsrcEq : (⟨l.sender, hlt⟩ : Fin n) = e.src := Fin.ext hls
  have hk : network.routers[l.sender]? = some network.routers[e.src] := by
    rw [Array.getElem?_eq_getElem hlt]; congr 1; simp [← hsrcEq]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  -- The transfer over the link delivers a route.
  have hspec : specOf e.dst l ∈ deliverLinkSpecs :=
    List.mem_filter.mpr ⟨mem_specOf e.dst hl, by simpa [specOf, hls] using hud⟩
  have ht := deliverVc _ hspec r (fun q hq => by cases hq; exact hrn)
    (by show IfaceBgp (role l.sender) r; rw [hls]; exact hri)
  obtain ⟨ex, hex, z, hz, hzn⟩ := through_of_triple ht
  have hlinkc := Array.all_eq_true'.mp (links_ok e.dst) l hl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlinkc
  obtain ⟨⟨hap, hadv⟩, _⟩ := hlinkc
  obtain ⟨q, hq, _⟩ := bgp_some e.src
  have hcfg : network.routers[e.src].config = configAt snapshot l.sender := by
    rw [config_eq e.src, hls]
  have hexm : ex ∈ xs := by
    rw [states_eq' Y hlt hsrcEq] at hxs
    exact exports_mem' hxs hq hap hadv hr (by rw [hcfg]; exact hex)
  have hzc : Bgp.importRoute network.routers[e.dst].config l.session ex = .ok (some z) := by
    rw [config_eq e.dst]; exact hz
  have hres : resolvedIn (Rib.ofRoutes (network.states Y e.dst.val).main) z = true := by
    simp only [resolvedIn, hzn]
    rw [states_eq, show (specOf e.dst l).session = l.session from rfl, hown l hl]
    simp
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs
    hxs
    ex hexm z hzc (by rw [index_eq e.dst]; exact hres)
  have hyn : y.network = FatTree.dst := by
    have h1 : y.network = z.network := congrArg Prod.fst hyk
    rw [h1, (importRoute_network hz).1, (exportRoute_network hex).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[e.dst].index).main)
    (old := (network.states Y network.routers[e.dst].index).bgp) hy
  have hbest : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  refine ⟨b, hbest, hbn.trans hyn, ?_⟩
  have hfit := (Every.ofKeepsP hinv).2.2.1 b hbest
    (by show blk b.network = true; rw [hbn, hyn]; simp [blk])
  rcases hfit with ⟨h0, _⟩ | hfit
  · exact absurd h0 (role_pos_of_upDown hud)
  · exact hfit

end FatTree.Open.K4.Trial
