import experiments.fattree.runs.trial.VCs

/-! The CB-edges' verification condition. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

theorem length_eq_size {l : AsPath} (h : ∀ s ∈ l, s.confederation = false) :
    AsPath.length l = l.size := by
  unfold AsPath.length
  rw [Array.filter_eq_self.mpr (by simpa using h)]

/-- Two learned routes for the destination: the one with the shorter AS path wins. -/
theorem beats {st : Bgp.RibSettings} {s : Bgp.Session} {s' : Bgp.Session} {r r' c d : Route}
    (hc : Imported s r c) (hd : Imported s' r' d)
    (hcl : ∀ x ∈ c.asPath, x.confederation = false) (hdl : ∀ x ∈ d.asPath, x.confederation = false)
    (hlt : d.asPath.size < c.asPath.size) (igp arr : Route → Nat) :
    Bgp.comparePreference st igp arr c d < 0 ∧ Bgp.comparePreference st igp arr d c > 0 := by
  obtain ⟨ca, hca, _, hcw, hclp, hcm, _⟩ := hc.bgp
  obtain ⟨da, hda, _, hdw, hdlp, hdm, _⟩ := hd.bgp
  have hcl' := length_eq_size hcl
  have hdl' := length_eq_size hdl
  rw [asPath_of hca] at hcl' hlt
  rw [asPath_of hda] at hdl' hlt
  apply Bgp.beats_of_prefCmp
  · simp [hda, BgpAttrs.isTrackableLocal, hdm]
  · simp [hca, BgpAttrs.isTrackableLocal, hcm]
  · simp [Bgp.prefCmp, hca, hda, hcw, hdw, hclp, hdlp, hc.proto, hd.proto, hcl', hdl',
      Bgp.cmpHigher, Bgp.cmpLower, Bgp.aggregatePreference, hlt,
      show ¬ ca.asPath.size < da.asPath.size by omega]
  · simp [Bgp.prefCmp, hca, hda, hcw, hdw, hclp, hdlp, hc.proto, hd.proto, hcl', hdl',
      Bgp.cmpHigher, Bgp.cmpLower, Bgp.aggregatePreference, hlt,
      show ¬ ca.asPath.size < da.asPath.size by omega]

theorem edge_vc {C : Ctx} {N : Network} (hc : AllFacts C N) (hs : N.stepCheck = true)
    (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) (hlt : l.sender < N.size)
    (hD : D C (asOf N v) = D C (asOf N l.sender) + 1) (Y : Fin N.size → RouterState)
    (hY : ∀ w, Inv C N w (Y w)) (hQu : Q C N ⟨l.sender, hlt⟩ .sel (Y ⟨l.sender, hlt⟩))
    (hown : Q C N v .conn (Y v)) :
    Q C N v .sel (N.system.update v Y #[]) := by
  have info := stepInfo hc hs v Y
  generalize N.system.update v Y #[] = st at info
  obtain ⟨p, cands, hp, hcands, hsel⟩ := info.cands
  have h2 : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 :=
    congrArg Prod.snd hsel
  obtain ⟨p', hp', hf⟩ := hc.router v
  rw [hp] at hp'; cases hp'
  have lf := hf.links l hl
  have hlt' : l.sender < N.routers.size := hlt
  -- the route the neighbor selected
  obtain ⟨r, hr, hrd⟩ := hQu.1
  have hgr := (hY ⟨l.sender, hlt⟩).2.1 r hr hrd
  obtain ⟨ra, hra⟩ := isBgp_bgp hgr.1
  have hcomm : ra.communities = {} := by simpa [Route.communities, hra] using hgr.2.1
  have hsize := hQu.2 r hr hrd
  simp only [Fin.val_mk] at hsize hgr
  have hloop : Bgp.AsPath.containsAs (#[AsSet.single l.session.remoteAs] ++ ra.asPath)
      l.session.localAs = false := by
    cases hca : Bgp.AsPath.containsAs (#[AsSet.single l.session.remoteAs] ++ ra.asPath)
      l.session.localAs with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨s, hs, ha⟩ := containsAs_iff.mp hca
      rcases Array.mem_append.mp hs with hs | hs
      · simp [AsSet.single] at hs; subst hs
        simp at ha
        exact lf.asne ha
      · rw [← asPath_of hra] at hs
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hs
        have := hgr.2.2.1.2 j hj _ ha
        rw [lf.las] at this
        omega
  obtain ⟨x, y, hx, hy⟩ := transfer_ok (c := N.routers[l.sender]!.config)
    (c' := N.routers[v].config) lf.ebgp lf.imp lf.mode lf.pol hra hcomm hloop
  have himpd := transfer (c := N.routers[l.sender]!.config) lf.ebgp lf.imp
    (fun P hP => by obtain ⟨P', hP', hacc⟩ := lf.pol; rw [hP] at hP'; cases hP'; exact hacc) hx hy
  -- the neighbor sends it
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := by simp [hlt']
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp lf.kbgp
  rw [routers_get! hlt] at hx hpk
  have hxm : x ∈ xs := exports_mem' hxs hpk (by simp [Bgp.Session.reverse, lf.ebgp])
    (by simpa [Bgp.Session.reverse] using lf.adv) (by rw [states_lt Y hlt]; exact hr) hx
  -- its next hop resolves
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) y = true := by
    unfold resolvedIn
    rw [himpd.nh]
    simp only [Bool.or_eq_true, beq_iff_eq]
    right
    have hrb := lf.resolv
    unfold resolvB at hrb
    simp only [Array.any_eq_true', Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hrb
    obtain ⟨b, hb, hbz, len, _, hbn⟩ := hrb
    obtain ⟨⟨rs, hm⟩, hbase⟩ := hown
    have hbm := hbase b hb hbz
    rw [hm] at hbm ⊢
    have hnf : b.nonForwarding = false := by
      simp only [zeroB, Bool.and_eq_true, Bool.not_eq_true'] at hbz; exact hbz.2
    exact resolvable_mainRib hbm hnf len.isLt hbn
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs x hxm y hy hres
  have hy'd : y'.network = FatTree.dst := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, himpd.net, hrd]
  have hv : v.val ≠ C.e0 := by
    intro hv
    have : asOf N v = C.a0 := by rw [hv, hc.a0]
    rw [this, D_a0] at hD
    omega
  -- the candidate from the same neighbor has a short path
  have hS : y'.asPath.size ≤ D C (asOf N v) := by
    obtain ⟨_, _, hex⟩ := cand_dst hc Y hY v hp hcands hy' hy'd
    obtain ⟨l', hl', hlt2, r', hr', hr'd, himpd'⟩ := hex hv
    obtain ⟨ya, hya, _, _, _, _, hyrf⟩ := himpd.bgp
    obtain ⟨ya', hya', hpath', _, _, _, hyrf'⟩ := himpd'.bgp
    have hrf := congrArg (fun k => k.2.1) hkey
    simp only [sourceKey, hya, hya', Option.map_some, hyrf, hyrf', Option.some.injEq,
      ReceivedFrom.ip.injEq] at hrf
    have hsnd := hf.uniq l' hl' l hl hrf
    have : (⟨l'.sender, hlt2⟩ : Fin N.size) = ⟨l.sender, hlt⟩ := Fin.ext hsnd
    rw [this] at hr'
    have := hQu.2 r' hr' hr'd
    simp only [Fin.val_mk] at this
    rw [asPath_of hya', hpath']
    simp
    omega
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy'
    exact ⟨b, h2 ▸ hb, hbn.trans hy'd⟩
  · intro b hb hbd
    rw [h2] at hb
    refine selectBgp_dominant (S := fun c => c.asPath.size ≤ D C (asOf N v))
      ⟨y', hy', hy'd, hS⟩ ?_ b hb hbd
    intro c hc' hcd hcS s hs' hsd hsS igp arr
    obtain ⟨hgc, _, hexc⟩ := cand_dst hc Y hY v hp hcands hc' hcd
    obtain ⟨hgs, _, hexs⟩ := cand_dst hc Y hY v hp hcands hs' hsd
    obtain ⟨_, _, _, _, _, _, himpc⟩ := hexc hv
    obtain ⟨_, _, _, _, _, _, himps⟩ := hexs hv
    exact beats himpc himps (fun x hx => (hgc.2.2.1.1 x hx).1) (fun x hx => (hgs.2.2.1.1 x hx).1)
      (by omega) igp arr

end FatTreeRF
