import experiments.fattree.runs.trial.Step

/-! # One update keeps or establishes `G` -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree Reasoning

theorem getElem!_fin (v : Fin N.size) : N.routers[v.val]! = N.routers[v] :=
  getElem!_pos N.routers v.val v.isLt

theorem rootLt : root < N.size := by rw [size_eq]; decide

def rootF : Fin N.size := ⟨root, rootLt⟩

structure RootFacts (r : Router) (p : BgpProcess) : Prop where
  links : ∀ l ∈ r.bgpLinks, ∀ x0 ∈ UU l.sender, x0.network = dst →
    sendRoutes r l N.routers[l.sender]! x0 = #[]
  nr : ∀ y ∈ UU root, y.network = dst → y.nonRouting = true → y ∈ SS root
  orig : ∃ pol, p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
    ∃ c ∈ CC root, c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0 ∧
    ∃ o, Bgp.redistribute r.config p pol .redistribute c = .ok (some o) ∧ o.network = dst

theorem root_facts {p : BgpProcess} (hp : N.routers[rootF].bgp = some p) :
    RootFacts N.routers[rootF] p := by
  show RootFacts (N.routers[root]'rootLt) p
  have hp : (N.routers[root]'rootLt).bgp = some p := hp
  have h := rootOk
  unfold rootB at h
  rw [Array.getElem?_eq_getElem rootLt] at h
  simp only at h
  generalize N.routers[root]'rootLt = r at h hp ⊢
  rw [hp] at h
  simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', Array.isEmpty_iff, Array.contains_iff_mem] at h
  obtain ⟨⟨hl, hnr⟩, ho⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro l hl' x0 hx0 hd
    rcases hl l hl' x0 hx0 with h | h
    · exact absurd hd h
    · exact h
  · intro y hy hyd hynr
    rcases hnr y hy with (h | h) | h
    · exact absurd hyd h
    · rw [hynr] at h; cases h
    · exact h
  · split at ho
    · cases ho
    · rename_i pol hpol
      refine ⟨pol, hpol, ?_⟩
      simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ho
      obtain ⟨c, hc, ⟨⟨hcnr, hca⟩, hcm⟩, hrest⟩ := ho
      refine ⟨c, hc, hcnr, hca, hcm, ?_⟩
      split at hrest
      · rename_i o ho
        exact ⟨o, ho, by simpa using hrest⟩
      · cases hrest

theorem G_root (Y : Fin N.size → RouterState) (hY : Keeps Y) (hW : W root (Y rootF)) :
    G root (N.system.update rootF Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step rootF Y
  rw [heq]
  obtain ⟨p, hp, F⟩ := local_facts' rootF
  have R := root_facts hp
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest_eq := congrArg Prod.snd hres
  simp only at hbest_eq
  have hold : N.states Y N.routers[rootF].index = Y rootF := by
    rw [index_eq]; exact states_lt Y rootLt
  have hfit := cands_fit hY hp hc
  -- every candidate for the destination is a shortest route
  have hall : ∀ y ∈ cands, y.network = dst → y ∈ SS root := by
    intro y hy hyd
    have hyU : y ∈ UU root := hfit y hy (blk_iff.mpr hyd)
    rcases cand_from hp hc hy with ⟨pol, mech, x, hx, hred⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩
    · exact R.nr y hyU hyd (redistribute_nonRouting hred)
    · exfalso
      obtain ⟨hadd, hgen, _⟩ := F.links l hl
      have hK := (keeps_states hY l.sender)
      obtain ⟨x0, hx0, hx0d, hyx⟩ := recv_in (Every.ofKeeps hK).2.2.1 (Every.ofKeeps hK).1 hadd hgen
        hxs hx himp hyd
      obtain ⟨hu, rfl⟩ := of_get? hk
      have := R.links l hl x0 hx0 hx0d
      rw [getElem!_eq hu] at this
      rw [this] at hyx
      simp at hyx
  -- some candidate for the destination
  have hex : ∃ y ∈ cands, y.network = dst := by
    obtain ⟨pol, hpol, c, hcC, hcnr, hca, hcm, o, ho, hod⟩ := R.orig
    have hcmain : c ∈ (N.states Y N.routers[rootF].index).main := by
      rw [hold, hW.choose_spec]
      have hcb : c ∈ N.routers[root]!.base := (Array.mem_filter.mp hcC).1
      exact mem_main_of_W hW hcb hcnr hca hcm
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horig, hc⟩ := bind_ok hc
    obtain ⟨announced, _, hc⟩ := bind_ok hc
    obtain ⟨received, _, hc⟩ := bind_ok hc
    obtain ⟨external, _, hc⟩ := bind_ok hc
    obtain ⟨aggs, _, hc⟩ := bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    subst hc
    have hxl : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if N.routers[rootF].config.exportBgpFromBgpRib = true then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      split <;> simp
    obtain ⟨zs, hzs⟩ := collect_each horig hxl
    have hoo : o ∈ originated := by
      refine collect_mem horig hxl hzs ?_
      simp only [hpol] at hzs
      exact collect_mem hzs (x := c) (Array.mem_toList_iff.mpr hcmain) (zs := #[o])
        (by
          have ho' : Bgp.redistribute (N.routers[rootF.val]'rootF.isLt).config p pol
            .redistribute c = .ok (some o) := ho
          simp [ho']; rfl) (by simp)
    obtain ⟨o', ho', ho'n⟩ := localBest_has (p := p) hoo
    obtain ⟨y, hy, hyk⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ ho') :
        o' ∈ localBest p originated ++ _ ++ aggs)
    refine ⟨y, hy, ?_⟩
    have := congrArg (·.1) hyk
    simp only [sourceKey] at this
    rw [this, ho'n, hod]
  obtain ⟨y, hy, hyd⟩ := hex
  apply G_of_step hY hst
  · intro r hr hrd
    rw [hbest_eq] at hr
    exact selectBgp_dominant (S := (· ∈ SS root)) ⟨y, hy, hyd, hall y hy hyd⟩
      (fun c hc hcd hcs => absurd (hall c hc hcd) hcs) r hr hrd
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (N.states Y N.routers[rootF].index).main)
      (old := (N.states Y N.routers[rootF].index).bgp) hy
    exact ⟨b, hbest_eq ▸ hb, hbn.trans hyd⟩

theorem G_child (v : Fin N.size) (l : BgpLink) (hl : l ∈ N.routers[v].bgpLinks)
    (hd : dist l.sender + 1 = dist v) (Y : Fin N.size → RouterState) (hY : Keeps Y)
    (hu : G l.sender (N.states Y l.sender)) (hW : W v (Y v)) :
    G v (N.system.update v Y #[]) := by
  obtain ⟨k, hk, L⟩ := link_facts v v.isLt l hl hd
  obtain ⟨huLt, hkEq⟩ := of_get? hk
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  obtain ⟨p, hp, F⟩ := local_facts' v
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest_eq := congrArg Prod.snd hres
  simp only at hbest_eq
  have hold : N.states Y N.routers[v].index = Y v := by
    rw [index_eq]; exact states_lt Y v.isLt
  have hfit := cands_fit hY hp hc
  obtain ⟨⟨b, hb, hbS, hbkeep⟩, hubest, humain⟩ := hu
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨e, z, he, hz, hzres, hrf⟩ := L.send b hbS
  obtain ⟨pk, hpk, Fk⟩ := local_facts l.sender huLt
  rw [hkEq] at hpk Fk
  have hek : e ∈ xs := by
    refine exports_mem' hxs hpk L.addPath hb ?_ he
    rcases hbkeep with h | h
    · exact Or.inl ⟨Fk.fromRib, h⟩
    · exact Or.inr h
  have hzres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [hold]; exact resolves hW hzres
  rw [getElem!_eq v.isLt] at hz
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e hek z hz hzres'
  have hbd : b.network = dst := by
    have := (Array.mem_filter.mp hbS).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1
  have hyd : y.network = dst := by
    have h1 := congrArg (·.1) hyz
    simp only [sourceKey] at h1
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hbd]
  -- the candidate is a shortest route
  have hyS : y ∈ SS v := by
    rcases cand_from hp hc hy with ⟨pol, mech, x, hx, hred⟩ |
        ⟨l', hl', k', hk', xs', hxs', x, hx, himp⟩
    · exfalso
      have hxd : x.network = dst := by rw [← redistribute_network hred]; exact hyd
      rw [hold] at hx
      have hxU : x ∈ UU v := (Every.ofKeeps (hY v)).1 x hx (blk_iff.mpr hxd)
      rw [redistribute_bgpRoute (L.allBgp x hxU hxd)] at hred
      cases hred
    · obtain ⟨hadd', hgen', _⟩ := F.links l' hl'
      by_cases hs : l'.sender = l.sender
      · have hV1 : Every (Fits blk (SC l.sender)) (N.states Y l'.sender).bgpBest := by
          intro r hr hrb
          rw [hs] at hr
          exact Array.mem_append_right _ (hubest r hr (blk_iff.mp hrb))
        have hV2 : Every (Fits blk (SC l.sender)) (N.states Y l'.sender).main := by
          intro r hr hrb
          rw [hs] at hr
          exact humain r hr (blk_iff.mp hrb)
        obtain ⟨x0, hx0, _, hyx⟩ := recv_in hV1 hV2 hadd' hgen' hxs' hx himp hyd
        have hkk : k' = k := by rw [hs, hk] at hk'; exact (Option.some.inj hk').symm
        subst hkk
        rw [← getElem!_fin v] at hl' hyx
        exact L.transfer l' hl' hs x0 hx0 y hyx
      · exfalso
        have hK := keeps_states hY l'.sender
        obtain ⟨x0, hx0, hx0d, hyx⟩ := recv_in (Every.ofKeeps hK).2.2.1 (Every.ofKeeps hK).1
          hadd' hgen' hxs' hx himp hyd
        unfold rfDistinct at hrf
        rw [getElem!_eq v.isLt] at hrf
        have h1 := Array.all_eq_true'.mp hrf l' hl'
        simp only [Bool.or_eq_true, beq_iff_eq, hs, false_or, Array.all_eq_true', bne_iff_ne,
          ne_eq] at h1
        obtain ⟨hu', hkEq'⟩ := of_get? hk'
        rw [← hkEq', ← getElem!_eq hu', ← getElem!_fin v] at hyx
        rw [← getElem!_eq v.isLt] at h1
        rcases h1 x0 hx0 with h | h
        · exact h hx0d
        · have := h y hyx
          have h2 := congrArg (·.2.1) hyz
          simp only [sourceKey] at h2
          exact this h2
  apply G_of_step hY hst
  · intro r hr hrd
    rw [hbest_eq] at hr
    refine selectBgp_dominant (S := (· ∈ SS v)) ⟨y, hy, hyd, hyS⟩ ?_ r hr hrd
    intro c hc hcd hcs s _ _ hsS igp arr
    exact beats (F.dom s hsS c (hfit c hc (blk_iff.mpr hcd)) hcd hcs) igp arr
  · obtain ⟨b', hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
      (old := (N.states Y N.routers[v].index).bgp) hy
    exact ⟨b', hbest_eq ▸ hb', hbn.trans hyd⟩

end FatTree.Plain.K4.Sol
