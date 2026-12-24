import experiments.fattree.runs.trial.Local

/-!
# Updates that select a route for the destination
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] network

theorem routeOk_spec {k r : Router} {l : BgpLink} {u : Route} (h : routeOkB k r l u = true) :
    ∃ e z, Bgp.exportRoute k.config l.session.reverse u = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) ∧ z.network = FatTree.dst ∧
      resolvesB r z = true := by
  unfold routeOkB at h
  split at h
  · rename_i e he
    split at h
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨e, z, he, hz, h.1, h.2⟩
    · cases h
  · cases h

theorem linkOk_spec {r : Router} {l : BgpLink} (h : linkOkB r l = true) :
    (∃ p, r.bgp = some p) ∧ l.session.reverse.additionalPaths = false ∧
      l.session.reverse.advertiseInactive = true ∧
      ∃ k, network.routers[l.sender]? = some k ∧ (∃ pk, k.bgp = some pk) ∧
        ∀ u ∈ U l.sender, u.network = FatTree.dst → IsBgpProto u → routeOkB k r l u = true := by
  unfold linkOkB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hb, hap⟩, hadv⟩, h⟩ := h
  refine ⟨Option.isSome_iff_exists.mp hb, hap, hadv, ?_⟩
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, Array.all_eq_true'] at h
    refine ⟨k, hk, Option.isSome_iff_exists.mp h.1, fun u hu hn hp => ?_⟩
    have := h.2 u hu
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hn, not_true_eq_false, false_or,
      Bool.not_eq_true', beq_iff_eq] at this
    rcases this with h1 | h1
    · rcases hp with hp | hp <;> simp [hp] at h1
    · exact h1
  · cases h

/-- **One step.** A router whose own main RIB is in place, reading a neighbor that selects a
route for the destination over a checked session, selects one. -/
theorem sel_update (i : Fin n) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hchk : linkOkB network.routers[i] l = true) (Y : Fin n → RouterState)
    (hInv : ∀ j, Inv j (Y j)) (hok : StateOk i (Y i)) (hsel : Sel (network.states Y l.sender)) :
    Sel (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  obtain ⟨⟨p, hp⟩, hap, hadv, k, hk, ⟨pk, hpk⟩, hall⟩ := linkOk_spec hchk
  obtain ⟨cands, hc, hb⟩ := bgp_sel hst hp
  obtain ⟨u, hu, hun⟩ := hsel
  have hsi := states_inv hInv l.sender
  have huU : u ∈ U l.sender := by
    refine hsi.1.1 u ?_ (by show blk u.network = true; rw [hun]; rfl)
    simp [hu]
  obtain ⟨e, z, he, hz, hzn, hres⟩ := routeOk_spec (hall u huU hun (hsi.2 u hu))
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hex := exports_mem_adv hxs hpk hap hadv hu he
  obtain ⟨y, hy, hys⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e hex z hz (resolved_of hok hres)
  obtain ⟨b, hbm, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
  refine ⟨b, ?_, ?_⟩
  · rw [hb]; exact hbm
  · rw [hbn, show y.network = z.network from congrArg Prod.fst hys, hzn]

/-- **Origination.** `edge0_0`, with its main RIB in place, selects a route for the
destination. -/
theorem sel_origin (i : Fin n) (hi : i.val = origin) (Y : Fin n → RouterState)
    (hok : StateOk i (Y i)) : Sel (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  have h := origin_ok
  unfold originCheck at h
  have hr : network.routers[origin]? = some network.routers[i] := by
    rw [← hi]; exact Array.getElem?_eq_getElem i.isLt
  rw [hr] at h
  dsimp only at h
  split at h
  · rename_i p hp
    simp only [Array.any_eq_true', List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    obtain ⟨c, hc, ⟨⟨⟨⟨hcn, ha⟩, hm⟩, hnr⟩, ⟨⟨name, mech⟩, hmem, hx⟩⟩⟩ := h
    split at hx
    · rename_i pol hpol
      split at hx
      · rename_i y hy
        simp only [beq_iff_eq] at hx
        obtain ⟨_, _, hbase⟩ := hok
        have hcm : c ∈ (Y i).main := hbase c hc ha hm hnr
        obtain ⟨cands, hcands, hb⟩ := bgp_sel hst hp
        unfold Router.bgpCandidates at hcands
        obtain ⟨originated, horig, hcands⟩ := bind_ok hcands
        obtain ⟨_, _, hcands⟩ := bind_ok hcands
        obtain ⟨_, _, hcands⟩ := bind_ok hcands
        obtain ⟨_, _, hcands⟩ := bind_ok hcands
        obtain ⟨_, _, hcands⟩ := bind_ok hcands
        simp only [pure, Except.pure, Except.ok.injEq] at hcands
        subst hcands
        have hmem' := hmem
        unfold bgpOrigination at hmem'
        obtain ⟨zs, hzs⟩ := collect_each horig hmem'
        have hzs' := hzs
        simp only [hpol] at hzs'
        have hyo : y ∈ originated := by
          refine collect_mem horig hmem' hzs ?_
          exact collect_mem hzs' (x := c) (zs := #[y]) (Array.mem_toList_iff.mpr hcm)
            (by erw [hy]; rfl) (by simp)
        obtain ⟨y', hy', hy'n⟩ := localBest_network p hyo
        obtain ⟨w, hw, hwy⟩ := evictSameSource_source
          (Array.mem_append_left _ (Array.mem_append_left _ hy'))
        obtain ⟨b, hbm, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hw
        refine ⟨b, ?_, ?_⟩
        · rw [hb]; exact hbm
        · rw [hbn, show w.network = y'.network from congrArg Prod.fst hwy, hy'n, hx]
      · cases hx
    · cases hx
  · cases h

end FatTree.Irregular.K12.Proof
