import experiments.fattree.runs.trial.Live

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model Reasoning Policy

theorem origin_lt : o < nR := by rw [nR_eq]; decide

theorem originCheckAt_facts {r : Router} {p : BgpProcess} (h : originCheckAt r = true)
    (hp : r.bgp = some p) : ∃ pol, p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
      ∃ c ∈ r.base, dstB c.network = true ∧ baseZero r c = true ∧
        ∃ z, Bgp.redistribute r.config p pol .redistribute c = .ok (some z) := by
  unfold originCheckAt at h
  rw [hp] at h
  simp only at h
  split at h
  · rename_i pol hpol
    simp only [Array.any_eq_true', Bool.and_eq_true] at h
    obtain ⟨c, hcb, ⟨hcd, hz⟩, hred⟩ := h
    split at hred
    · rename_i z hzred
      exact ⟨pol, hpol, c, hcb, hcd, hz, z, hzred⟩
    · cases hred
  · cases h

/-- `edge0_0` has a candidate for the destination once its main RIB holds its connected routes. -/
theorem origin_cand (Y : Fin network.size → RouterState) {p : BgpProcess} {cands : Array Route}
    (hp : (R o).bgp = some p)
    (hc : (R o).bgpCandidates network.routers p (network.states Y) (Y ⟨o, o_lt⟩)
      (Rib.ofRoutes (Y ⟨o, o_lt⟩).main) #[] = .ok cands)
    (hB : BaseIn o (Y ⟨o, o_lt⟩)) : ∃ y ∈ cands, y.network = FatTree.dst := by
  have g := routerFacts origin_lt
  obtain ⟨pol, hpol, c, hcb, hcd, hz, z, hzred⟩ := originCheckAt_facts originCheck_ok hp
  have hcm : c ∈ (Y ⟨o, o_lt⟩).main := by
    obtain ⟨rs, hm, hin⟩ := hB
    rw [hm]; exact hin c hcb hz
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨announced, hannd, hc⟩ := bind_ok hc
  obtain ⟨received, hrecv, hc⟩ := bind_ok hc
  obtain ⟨external, hextl, hc⟩ := bind_ok hc
  obtain ⟨aggs, haggs, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  simp only [g.exp, ite_true] at horig
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)] := by simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  simp only [hpol] at hzs
  have hz' : z ∈ originated := by
    refine collect_mem horig hmem (by simp only [hpol]; exact hzs) ?_
    refine collect_mem hzs (x := c) (zs := #[z]) (Array.mem_toList_iff.mpr hcm) ?_ (by simp)
    simp [hzred, bind, Except.bind, pure, Except.pure]
  obtain ⟨y1, hy1, hy1n⟩ := localBest_net (p := p) hz'
  obtain ⟨y2, hy2, hkey⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy1) : y1 ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨y2, hy2, ?_⟩
  have := congrArg (·.1) hkey
  simp only [sourceKey] at this
  rw [this, hy1n, redistribute_network hzred]
  simpa [dstB] using hcd

theorem origin_step (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k (Y k))
    (hB : BaseIn o (Y ⟨o, o_lt⟩)) : P o (network.system.update ⟨o, o_lt⟩ Y #[]) := by
  obtain ⟨st, hP⟩ := parts ⟨o, o_lt⟩ Y
  rw [hP.upd]
  obtain ⟨p, cands, hp, hc, hsel⟩ := hP.cands
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y ⟨o, o_lt⟩).main)
      (Y ⟨o, o_lt⟩).bgp cands).2 := by
    rw [← hsel]
  unfold P
  refine ⟨?_, ?_, ?_⟩
  · have h0 := base_of_parts hP
    exact h0
  · obtain ⟨y, hy, hyd⟩ := origin_cand Y hp hc hB
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y ⟨o, o_lt⟩).main) (old := (Y ⟨o, o_lt⟩).bgp) hy
    exact ⟨b, by rw [hbest]; exact hb, hbn.trans hyd⟩
  · intro x hx hxd
    have hxc : x ∈ cands := mem_selectBgp (Or.inr (by rw [← hbest]; exact hx))
    rcases cand_cases ⟨o, o_lt⟩ Y hp hc hxc hxd with ⟨_, b, hb, hpath, _, _⟩ |
      ⟨l, hl, hls, r', hr', hlearn⟩
    · rw [asPath_of hb, hpath, dist_o]; rfl
    · obtain ⟨_, _, _, _, _, _, _, hio, _⟩ := learned_walk hl (hY ⟨l.sender, hls⟩ r' hr') hlearn hxd
      exact absurd rfl hio

end FatTree.Plain.K12.Sol
