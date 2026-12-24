import experiments.fattree.runs.trial.Hop

/-!
# `edge0_0` selects its own route for the destination
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem twelve_lt : 12 < network.size := by native_decide

def e00 : Fin network.size := ⟨12, twelve_lt⟩

theorem originB_spec (p : BgpProcess) (hp : network.routers[e00].bgp = some p) :
    ∃ c ∈ network.routers[e00].base, c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false ∧
      ∃ name mech, (name, mech) ∈ bgpOrigination network.routers[e00].config p ∧
        ∃ pol, name.bind network.routers[e00].config.routingPolicies.find? = some pol ∧
          ∃ y, Bgp.redistribute network.routers[e00].config p pol mech c = .ok (some y) ∧
            blk y.network = true := by
  have h := originB_ok
  unfold originB at h
  rw [Array.getElem?_eq_getElem twelve_lt] at h
  dsimp only at h
  have hp' : (network.routers[12]'twelve_lt).bgp = some p := hp
  rw [hp'] at h
  simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_true] at h
  obtain ⟨c, hc, ⟨⟨ha, hm⟩, hnr⟩, ⟨name, mech⟩, hnm, hx⟩ := h
  refine ⟨c, hc, ha, hm, hnr, name, mech, hnm, ?_⟩
  split at hx
  · rename_i pol hpol
    split at hx
    · rename_i y hy
      exact ⟨pol, hpol, y, hy, hx⟩
    · cases hx
  · cases hx

theorem originNoImport_spec :
    network.routers[e00].announcements = #[] ∧
    (∀ p, network.routers[e00].bgp = some p → p.aggregates = #[]) ∧
    ∀ l ∈ network.routers[e00].bgpLinks, ∃ hk : l.sender < network.size,
      l.session.reverse.additionalPaths = false ∧
      (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
      ∀ m ∈ U l.sender, blk m.network = true →
        (∀ e, Bgp.exportRoute network.routers[l.sender].config l.session.reverse m = .ok (some e) →
          noRoute (Bgp.importRoute network.routers[e00].config l.session e) = true) ∧
        (m.isBgpRoute = false → ∀ e, Bgp.exportMainRibRoute network.routers[l.sender].config
          l.session.reverse m (attrP network.routers[l.sender]) = .ok (some e) →
          noRoute (Bgp.importRoute network.routers[e00].config l.session e) = true) := by
  have h := originNoImportB_ok
  unfold originNoImportB at h
  rw [Array.getElem?_eq_getElem twelve_lt] at h
  simp only [Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨⟨⟨hann, _⟩, hagg⟩, hlinks⟩ := h
  refine ⟨?_, fun p hp => ?_, fun l hl => ?_⟩
  · show (network.routers[12]'twelve_lt).announcements = #[]
    simpa using hann
  · have hp' : (network.routers[12]'twelve_lt).bgp = some p := hp
    rw [hp'] at hagg
    simpa using hagg
  · have := hlinks l hl
    by_cases hk : l.sender < network.size
    · rw [Array.getElem?_eq_getElem hk] at this
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at this
      obtain ⟨⟨hadd, hgen⟩, hall⟩ := this
      refine ⟨hk, hadd, fun g hg => hgen g hg, fun m hm hb => ?_⟩
      rcases hall m hm with h | ⟨h1, h2⟩
      · rw [hb] at h; cases h
      · refine ⟨fun e he => ?_, fun hnb e he => ?_⟩
        · rw [he] at h1; exact h1
        · rw [hnb] at h2
          rcases h2 with h2 | h2
          · cases h2
          · rw [he] at h2; exact h2
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hk)] at this
      cases this

theorem blk_eq {n : Prefix} (h : blk n = true) : n = FatTree.dst := by
  simpa [blk] using h

theorem origin (Y : Fin network.size → RouterState) (hY : ∀ j, Inv j (Y j))
    (hconn : Conn e00 (Y e00)) : Good (network.system.update e00 Y #[]) := by
  have hinv := inv_update e00 Y #[] rfl hY
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok e00 Y #[] (by simp)
  rw [heq] at hinv ⊢
  have hidx := index_eq e00
  obtain ⟨p, hp, _⟩ := bgp_some e00
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hc, ha, hm, hnr, name, mech, hnm, pol, hpol, y, hy, hyb⟩ := originB_spec p hp
  have hcm : c ∈ (network.states Y network.routers[e00].index).main := by
    rw [hidx, states_eq Y _ e00.isLt]
    obtain ⟨rs, hrs, hbase⟩ := hconn
    rw [hrs]
    exact mem_mainRib_min (hbase c hc) hnr ha hm
  obtain ⟨z, hz, hzn⟩ := bgpCandidates_originated hcands hcm hnm hpol hy
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[e00].index).main)
    (old := (network.states Y network.routers[e00].index).bgp) hz
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[e00].index).main)
      (network.states Y network.routers[e00].index).bgp cands).2 := by
    rw [← hsel]
  rw [← hbest] at hb
  have hbd : b.network = FatTree.dst := by rw [hbn, hzn]; exact blk_eq hyb
  obtain ⟨hann, hagg, hlinks⟩ := originNoImport_spec
  -- The best path is the route `edge0_0` originates.
  have hbnr : b.nonRouting = true := by
    rcases bgpCandidates_from hcands hbc with ⟨_, _, _, _, hr⟩ | ⟨a, ha, _⟩ |
        ⟨l, hl, k, hk, xs, hxs, x, hx, hi⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hbys⟩
    · exact redistribute_nonRouting hr
    · rw [hann] at ha; simp at ha
    · exfalso
      obtain ⟨hks, hadd, hgen, hall⟩ := hlinks l hl
      rw [Array.getElem?_eq_getElem hks] at hk
      cases hk
      have hxb : blk x.network = true := by
        rw [← (importRoute_network hi).1, hbd]; simp [blk]
      have hkb := Every.ofKeeps (inv_states Y hY l.sender)
      obtain ⟨m, hmU, hmb, hm⟩ := exports_inBlock hxs hkb.2.2.1 hkb.1 hadd hgen hx hxb
      rcases hm with hm | ⟨hnb, hm⟩
      · exact noRoute_ok ((hall m hmU hmb).1 x hm) hi
      · exact noRoute_ok ((hall m hmU hmb).2 hnb x hm) hi
    · simp at ha
    · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys b hbys
      rw [hagg p hp] at ha; simp at ha
  have hbU : b ∈ U e00.val := hinv.1 b (Array.mem_append_right _ hb) (dst_blk hbd)
  have hbr := routes_of e00 hbU (dst_blk hbd)
  have h12 : (e00.val == 12) = true := rfl
  simp only [h12, ite_true, hbnr] at hbr
  rcases hbr with h | ⟨hbgp, hself⟩
  · cases h
  · exact ⟨b, hb, hbd, hbgp, Or.inr hself⟩

end FatTree.Irregular.K4.Trial
