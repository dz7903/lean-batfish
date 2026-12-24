import experiments.fattree.runs.trial.Live

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

section
variable {N : Network} {U Rr : Nat → Array Route} {e00 : Fin N.size}
  {E : List (IndexedCBGraph.Edge N.size Bool)}

/-- The CB-root of `edge0_0`: once its main RIB has its connected route for the destination, it
selects the BGP route it originates for it, which it sends on. -/
theorem root_qt (H : Hyps N U Rr e00 E) {Y : Fin N.size → RouterState} {x : Input}
    (hx : Quiet N e00 x) (hY : ∀ w, Inv N U w (Y w)) (hown : QF N Rr e00 (Y e00)) :
    QT N e00 (N.system.update e00 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step H e00 Y hx
  rw [heq]
  have hinv := inv_step H hx hY hst
  obtain ⟨p, hp, hagg, name, mech, pol, c, y0, hmem, hpol, hc, hcd, hred⟩ := H.ePol
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hold : N.states Y N.routers[e00].index = Y e00 := old_eq H e00 Y
  have hcm : c ∈ (N.states Y N.routers[e00].index).main := by rw [hold]; exact hown.2 c hc hcd
  have hcand : ∃ y ∈ cands, y.network = dst := by
    have hc2 := hcands
    unfold Router.bgpCandidates at hc2
    obtain ⟨originated, horig, h⟩ := bind_ok hc2
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hmem' := hmem
    unfold bgpOrigination at hmem'
    obtain ⟨zs, hzs⟩ := collect_each horig hmem'
    have hzs0 := hzs
    simp only [hpol] at hzs
    have hy0 : y0 ∈ zs := collect_mem hzs (x := c) (Array.mem_toList_iff.mpr hcm) (zs := #[y0])
      (by simp only [bind, Except.bind, pure, Except.pure]; rw [hred]; rfl) (by simp)
    have hy0o := collect_mem horig hmem' hzs0 hy0
    obtain ⟨y1, hy1, hy1n⟩ := localBest_has p hy0o
    obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source (x := y1)
      (Array.mem_append_left _ (Array.mem_append_left _ hy1))
    refine ⟨y2, hy2, ?_⟩
    have := congrArg (·.1) hy2k
    simp only [sourceKey] at this
    rw [this, hy1n, redistribute_network hred, hcd]
  obtain ⟨y, hy, hyd⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[e00].index).main)
    (old := (N.states Y N.routers[e00].index).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hres; simp only at this; rw [this]; exact hb
  have hbd : b.network = dst := hbn.trans hyd
  have hbc : b ∈ cands := by
    have := congrArg Prod.snd hres; simp only at this; rw [this] at hb'
    exact mem_selectBgp (Or.inr hb')
  have hbU : b ∈ U e00 := (Every.ofKeeps hinv.1).2.2.1 b hb' (inBlock_dst hbd)
  have hdisj : b.nonRouting = true ∨ b.isBgpRoute = true := by
    rcases bgpCandidates_from hcands hbc with ⟨_, _, _, _, hr'⟩ | ⟨a, ha, _⟩ |
        ⟨l, hl, k, hk, xs, hxs, x', hx', hz⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hb''⟩
    · exact Or.inl (redistribute_nonRouting hr')
    · rw [H.eAnn] at ha; simp at ha
    · right
      have hblk := H.block e00
      simp only [Network.blockRouterCheck, Bool.and_eq_true] at hblk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hbgpc⟩ := hblk
      simp only [bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at hbgpc
      obtain ⟨⟨⟨_, _⟩, _⟩, hlk⟩ := hbgpc
      have hlk' := hlk l hl
      rw [hk] at hlk'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlk'
      obtain ⟨⟨hadd, hgen⟩, _⟩ := hlk'
      have hfit := received_fits (U := (U e00).filter (·.isBgpRoute)) hxs (states_inv hY _).1
        hadd (fun g hg => by simp only [Array.all_eq_true'] at hgen; exact hgen g hg)
        (H.eRecv l hl k hk) hx' hz (inBlock_dst hbd)
      exact (Array.mem_filter.mp hfit).2
    · rw [hx] at ha; simp at ha
    · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys b hb''
      rw [hagg] at ha; simp at ha
  obtain ⟨hbB, hself⟩ := H.eU b hbU hbd hdisj
  exact ⟨b, hb', hbd, hbB, by simp [keepB, hself]; exact Or.inl H.eExp⟩

end

end FatTree.Irregular.K12.Sol
