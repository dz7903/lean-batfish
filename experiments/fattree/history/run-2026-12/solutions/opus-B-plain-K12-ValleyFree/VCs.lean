import experiments.fattree.runs.trial.Step

/-! # The verification conditions of the CB-graph, one router at a time -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model Reasoning

theorem dist_e0 : dist e0 = 0 := by native_decide

theorem e0_dstB : (routerAt N e0).base.any (·.network == dst) = true := by native_decide

theorem e0_dst : ∃ y ∈ (routerAt N e0).base, y.network = dst := by
  have := e0_dstB
  simp only [Array.any_eq_true', beq_iff_eq] at this
  exact this

theorem eq_e0_of_origOkB {v : Fin N.size} {z : Route} (h : origOkB v z = true) : v = e0 := by
  unfold origOkB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem origOkB_facts {v : Fin N.size} {z : Route} (h : origOkB v z = true) :
    z.asPath.length = 0 ∧ ∃ b, z.bgp = some b ∧ b.weight = 32768 ∧ b.communities = {} ∧
      b.isTrackableLocal = true ∧ b.receivedFrom = .self := by
  unfold origOkB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hl⟩, hm⟩ := h
  refine ⟨hl, ?_⟩
  split at hm
  · rename_i b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨b, hb, hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩
  · cases hm

theorem learned_not_trackable {s : Bgp.Session} {y : Route} (h : Learned s y) :
    (y.bgp.getD {}).isTrackableLocal = false := by
  obtain ⟨b, hb, _, _, _, ho, _⟩ := h.bgp
  simp [hb, BgpAttrs.isTrackableLocal, ho]

theorem asPath_eq {y : Route} {b : BgpAttrs} (h : y.bgp = some b) : y.asPath = b.asPath := by
  simp [Route.asPath, h]

theorem prefCmp_weight {c s : Route} {bc bs : BgpAttrs} (hc : c.bgp = some bc)
    (hs : s.bgp = some bs) (hw : bc.weight < bs.weight) :
    Bgp.prefCmp c s = -1 ∧ Bgp.prefCmp s c = 1 := by
  unfold Bgp.prefCmp
  simp [hc, hs, Bgp.cmpHigher, hw, Nat.not_lt.mpr (Nat.le_of_lt hw), Nat.ne_of_lt hw]

theorem prefCmp_len {c s : Route} {bc bs : BgpAttrs} (hc : c.bgp = some bc)
    (hs : s.bgp = some bs) (hw : bc.weight = bs.weight) (hlp : bc.localPreference = bs.localPreference)
    (hp : c.protocol = s.protocol) (hl : bs.asPath.length < bc.asPath.length) :
    Bgp.prefCmp c s = -1 ∧ Bgp.prefCmp s c = 1 := by
  unfold Bgp.prefCmp
  simp [hc, hs, Bgp.cmpHigher, Bgp.cmpLower, hw, hlp, hp, hl, Nat.not_lt.mpr (Nat.le_of_lt hl)]

/-! ## The invariant -/

theorem inv_update (v : Fin N.size) (Y : N.system.States) (hY : ∀ w, Inv w (Y w)) :
    Inv v (N.system.update v Y #[]) := by
  obtain ⟨p, hf⟩ := routerFacts v
  obtain ⟨cands, hc, hsel, hmain⟩ := update_shape v Y hf
  generalize N.system.update v Y #[] = st at hsel hmain ⊢
  obtain ⟨hsel1, hsel2⟩ := Prod.ext_iff.mp hsel
  simp only at hsel1 hsel2
  have hb1 : ∀ y ∈ st.bgp, y ∈ cands := fun y hy =>
    mem_selectBgp (Or.inl (by rw [hsel1] at hy; exact hy))
  have hb2 : ∀ y ∈ st.bgpBest, y ∈ cands := fun y hy =>
    mem_selectBgp (Or.inr (by rw [hsel2] at hy; exact hy))
  refine ⟨?_, ?_, ?_⟩
  · intro y hy hyd
    rw [hmain] at hy
    rcases Array.mem_append.mp (mem_mainRib hy) with hy | hy
    · exact Or.inl hy
    · exact Or.inr (cands_ok hf hY hc (hb2 y (Array.mem_filter.mp hy).1) hyd).2.1
  · intro y hy hyd
    obtain ⟨h1, h2, _⟩ := cands_ok hf hY hc (hb1 y hy) hyd
    exact ⟨h1, h2⟩
  · intro y hy hyd
    obtain ⟨h1, h2, _⟩ := cands_ok hf hY hc (hb2 y hy) hyd
    exact ⟨h1, h2⟩

theorem inv_empty (v : Fin N.size) : Inv v {} := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-! ## The main RIB: a root of every router -/

theorem conn_update (v : Fin N.size) (Y : N.system.States) :
    Q v .conn (N.system.update v Y #[]) := by
  obtain ⟨p, hf⟩ := routerFacts v
  obtain ⟨cands, hc, hsel, hmain⟩ := update_shape v Y hf
  generalize N.system.update v Y #[] = st at hsel hmain ⊢
  obtain ⟨hsel1, hsel2⟩ := Prod.ext_iff.mp hsel
  simp only at hsel1 hsel2
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨k, lf⟩ := hf.links l hl
    obtain ⟨b, hb, ha, hm, hnr, hnf, hnet⟩ := lf.conn
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_zero (Array.mem_append_left _ hb) hnr ha hm) hnf
      b.network.len.isLt hnet
  · intro y hy hyd
    obtain ⟨ha, hm, hnr⟩ := hf.base y hy hyd
    rw [hmain]
    exact mem_mainRib_zero (Array.mem_append_left _ hy) hnr ha hm

/-! ## The root: `edge0_0` selects the route it originates -/

theorem root_update (Y : N.system.States) (hY : ∀ w, Inv w (Y w))
    (hconn : Q e0 .conn (Y e0)) : Q e0 .best (N.system.update e0 Y #[]) := by
  obtain ⟨p, hf⟩ := routerFacts e0
  obtain ⟨cands, hc, hsel, hmain⟩ := update_shape e0 Y hf
  generalize N.system.update e0 Y #[] = st at hsel hmain ⊢
  obtain ⟨_, hsel2⟩ := Prod.ext_iff.mp hsel
  simp only at hsel2
  -- `edge0_0` originates a route from its route for the destination.
  obtain ⟨y0, hy0, hy0d⟩ := e0_dst
  have hy0m : y0 ∈ (Y e0).main := hconn.2 y0 hy0 hy0d
  have ho := hf.orig rfl
  unfold originatesB at ho
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at ho
  obtain ⟨nm, hnm, hm⟩ := (ho y0 hy0).resolve_left (by simpa using hy0d)
  split at hm
  · rename_i pol hpol
    split at hm
    · rename_i z hz
      obtain ⟨y', ⟨nm', hnm', pol', hpol', x', hx', hred'⟩, hy'n, y, hyc, hsk⟩ :=
        cands_orig hc hnm hpol hy0m hz
      have hy'd : y'.network = dst :=
        hy'n.trans ((Reasoning.redistribute_network hz).trans hy0d)
      have hx'd : x'.network = dst := (Reasoning.redistribute_network hred').symm.trans hy'd
      -- The originated route is good.
      have hy'o : origOkB e0 y' = true := by
        rcases (hY e0).1 x' hx' hx'd with hxb | hxb
        · have hr := hf.redist
          unfold redistOkB at hr
          simp only [List.all_eq_true] at hr
          have hr := hr nm' hnm'
          obtain ⟨name, mech⟩ := nm'
          simp only [] at hr hpol'
          rw [hpol'] at hr
          simp only [Array.all_eq_true'] at hr
          have hr := hr x' hxb
          simpa [hx'd, hred'] using hr
        · rw [redistribute_bgpRoute hxb] at hred'; cases hred'
      obtain ⟨_, b', hb', _, _, _, hb'r⟩ := origOkB_facts hy'o
      -- So is the candidate of the same source.
      have hyd : y.network = dst := (congrArg (·.1) hsk).trans hy'd
      have hyrf : y.bgp.map (·.receivedFrom) = some .self := by
        have := congrArg (·.2.1) hsk
        simp only [sourceKey] at this
        rw [this, hb']; simp [hb'r]
      have hyS : origOkB e0 y = true := by
        rcases (cands_ok hf hY hc hyc hyd).2.2 with h | ⟨l, _, _, _, _, _, _, _, hl⟩
        · exact h
        · obtain ⟨b, hb, _, _, _, _, hrf⟩ := hl.bgp
          rw [hb] at hyrf; simp [hrf] at hyrf
      -- Originated routes beat learned ones.
      have hdom : ∀ c ∈ cands, c.network = dst → ¬ origOkB e0 c = true → ∀ s ∈ cands,
          s.network = dst → origOkB e0 s = true → ∀ igp arr,
          Bgp.comparePreference (Bgp.ribSettings p) igp arr c s < 0 ∧
            Bgp.comparePreference (Bgp.ribSettings p) igp arr s c > 0 := by
        intro c hcc hcd hcS s _ _ hsS igp arr
        rcases (cands_ok hf hY hc hcc hcd).2.2 with h | ⟨l, _, _, _, _, _, _, _, hl⟩
        · exact absurd h hcS
        obtain ⟨bc, hbc, hwc, _, _, _, _⟩ := hl.bgp
        obtain ⟨_, bs, hbs, hws, _, _, _⟩ := origOkB_facts hsS
        have hnt := learned_not_trackable hl
        obtain ⟨h1, h2⟩ := prefCmp_weight hbc hbs (by omega)
        refine ⟨?_, ?_⟩
        · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c s (by simp [hnt]) (by omega)]; omega
        · rw [Bgp.comparePreference_eq_prefCmp _ igp arr s c (by simp [hnt]) (by omega)]; omega
      have hall := selectBgp_dominant (main := Rib.ofRoutes (Y e0).main) (old := (Y e0).bgp)
        ⟨y, hyc, hyd, hyS⟩ hdom
      refine ⟨?_, ?_⟩
      · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (Y e0).main) (old := (Y e0).bgp) hyc
        have hbd : b.network = dst := hbn.trans hyd
        obtain ⟨hl0, bb, hbb, _, hcm, _⟩ := origOkB_facts (hall b hb hbd)
        exact ⟨b, hsel2 ▸ hb, hbd, by rw [hl0, dist_e0], bb, hbb, hcm⟩
      · intro x hx hxd
        rw [hsel2] at hx
        rw [(origOkB_facts (hall x hx hxd)).1, dist_e0]
    · simp at hm
  · simp at hm

/-! ## The edges: a shortest route crosses a link -/

theorem edge_update {v k : Fin N.size} {l : BgpLink} (hl : l ∈ (routerAt N v).bgpLinks)
    (hk : k.val = l.sender) (hd : dist v = dist k + 1) (Y : N.system.States)
    (hY : ∀ w, Inv w (Y w)) (hQ : Q k .best (Y k)) (hconn : Q v .conn (Y v)) :
    Q v .best (N.system.update v Y #[]) := by
  obtain ⟨p, hf⟩ := routerFacts v
  obtain ⟨cands, hc, hsel, hmain⟩ := update_shape v Y hf
  generalize N.system.update v Y #[] = st at hsel hmain ⊢
  obtain ⟨_, hsel2⟩ := Prod.ext_iff.mp hsel
  simp only at hsel2
  obtain ⟨k', lf⟩ := hf.links l hl
  have hkk : k' = k := Fin.ext (lf.sender.trans hk.symm)
  subst hkk
  have hve : v ≠ e0 := by
    intro h; subst h; rw [dist_e0] at hd; omega
  -- The neighbor's shortest route, sent and imported.
  obtain ⟨⟨r0, hr0, hr0d, hr0l, b, hb, hbc⟩, hQall⟩ := hQ
  obtain ⟨hgood0, _⟩ := (hY k').2.2 r0 hr0 hr0d
  have hloop : Bgp.AsPath.containsAs (#[AsSet.single l.session.remoteAs] ++ b.asPath)
      l.session.localAs = false := by
    have hlen : r0.asPath.length = dist k' := hr0l
    unfold goodB at hgood0
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      beq_iff_eq] at hgood0
    have hall := (hgood0.2.resolve_left (by omega)).2
    rw [asPath_eq hb] at hall
    simp only [Bgp.AsPath.containsAs, Array.any_append, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · simp only [Array.any_eq_false', Array.mem_singleton]
      intro s hs; subst hs
      have h1 := lf.hdasK; have h2 := lf.hdasV
      have hne : l.session.remoteAs ≠ l.session.localAs := by intro he; rw [he] at h1; omega
      simp [Bgp.AsSet.contains, AsSet.single, hne, Ne.symm hne]
    · simp only [Array.any_eq_false', Bgp.AsSet.contains, Array.contains_iff_mem]
      intro s hs hmem
      simp only [Array.all_eq_true', decide_eq_true_eq] at hall
      have := hall s hs _ hmem
      rw [lf.hdasV] at this; omega
  obtain ⟨x, z, hx, hz⟩ := export_import_some lf.plain hb hbc hloop
  obtain ⟨hzn, hzp, _, hzl⟩ := export_import lf.plain hx hz
  have hzd : z.network = dst := hzn.trans hr0d
  -- It is among what the neighbor sends, and its next hop resolves.
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl (k := routerAt N k')
    (by rw [← lf.sender]; simp [routerAt])
  have hxs' := hxs
  rw [← lf.sender, states_lt Y k'.isLt] at hxs'
  obtain ⟨pk, hfk⟩ := routerFacts k'
  have hxm := mem_exports_of hxs' hfk.bgp lf.noAddPath lf.inactive hr0 hx
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hzl.nextHop]
    simp [hconn.1 l hl]
  obtain ⟨y, hyc, hsk⟩ := (bgpCandidates_mem hc).2 l hl (routerAt N k')
    (by rw [← lf.sender]; simp [routerAt]) xs hxs x hxm z hz hres
  have hyd : y.network = dst := (congrArg (·.1) hsk).trans hzd
  -- The candidate from that neighbor has length `dist v`.
  have hylen : y.asPath.length = dist v := by
    rcases (cands_ok hf hY hc hyc hyd).2.2 with h | ⟨l', hl', k'', hk'', r', hr', hr'd, hpath, hl''⟩
    · exact absurd (eq_e0_of_origOkB h) hve
    · have hrf := congrArg (·.2.1) hsk
      simp only [sourceKey] at hrf
      obtain ⟨by', hby', _, _, _, _, hrfy⟩ := hl''.bgp
      obtain ⟨bz, hbz, _, _, _, _, hrfz⟩ := hzl.bgp
      rw [hby', hbz] at hrf
      simp only [Option.map_some, Option.some.injEq, hrfy, hrfz, ReceivedFrom.ip.injEq] at hrf
      have hsend := lf.uniq l' hl' hrf
      have : k'' = k' := Fin.ext (hk''.trans (hsend.trans lf.sender.symm))
      rw [this] at hr'
      rw [hpath, length_prepend, hQall r' hr' hr'd, hd]
  -- Shorter routes win.
  have hdom : ∀ c ∈ cands, c.network = dst → ¬ c.asPath.length = dist v → ∀ s ∈ cands,
      s.network = dst → s.asPath.length = dist v → ∀ igp arr,
      Bgp.comparePreference (Bgp.ribSettings p) igp arr c s < 0 ∧
        Bgp.comparePreference (Bgp.ribSettings p) igp arr s c > 0 := by
    intro c hcc hcd hcS s hsc hsd hsS igp arr
    obtain ⟨hgc, _, hoc⟩ := cands_ok hf hY hc hcc hcd
    obtain ⟨_, _, hos⟩ := cands_ok hf hY hc hsc hsd
    rcases hoc with h | ⟨_, _, _, _, _, _, _, _, hlc⟩
    · exact absurd (eq_e0_of_origOkB h) hve
    rcases hos with h | ⟨_, _, _, _, _, _, _, _, hls⟩
    · exact absurd (eq_e0_of_origOkB h) hve
    obtain ⟨bc, hbc, hwc, hlpc, _, _, _⟩ := hlc.bgp
    obtain ⟨bs, hbs, hws, hlps, _, _, _⟩ := hls.bgp
    have hgc' : dist v ≤ c.asPath.length := by
      unfold goodB at hgc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgc
      exact hgc.1
    rw [asPath_eq hbc] at hgc' hcS
    rw [asPath_eq hbs] at hsS
    obtain ⟨h1, h2⟩ := prefCmp_len hbc hbs (by omega) (by omega)
      (hlc.protocol.trans hls.protocol.symm) (by omega)
    exact Bgp.beats_of_prefCmp _ (learned_not_trackable hls) (learned_not_trackable hlc)
      (by omega) (by omega) igp arr
  have hall := selectBgp_dominant (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp)
    (S := fun c => c.asPath.length = dist v) ⟨y, hyc, hyd, hylen⟩ hdom
  refine ⟨?_, ?_⟩
  · obtain ⟨b', hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hyc
    have hbd : b'.network = dst := hbn.trans hyd
    rcases (cands_ok hf hY hc (mem_selectBgp (Or.inr hb')) hbd).2.2 with
      h | ⟨_, _, _, _, _, _, _, _, hlb⟩
    · exact absurd (eq_e0_of_origOkB h) hve
    obtain ⟨bb, hbb, _, _, hcm, _, _⟩ := hlb.bgp
    exact ⟨b', hsel2 ▸ hb', hbd, hall b' hb' hbd, bb, hbb, hcm⟩
  · intro x hx hxd
    rw [hsel2] at hx
    exact hall x hx hxd

end FatTree.Plain.Trial
