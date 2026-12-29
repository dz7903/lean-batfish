import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.PostStep

/-!
# Updates keep the invariant
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning FatTree

variable {p : Prefix} {t : Nat}

theorem states_self (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y network.routers[i].index = Y i := by
  have hi : network.routers[i].index = i.val := index_eq i
  unfold Network.states
  rw [dif_pos (by rw [hi]; exact i.isLt)]
  congr 1
  exact Fin.ext hi

theorem states_of (Y : Fin network.size → RouterState) {n : Nat} (h : n < network.size) :
    network.states Y n = Y ⟨n, h⟩ := by
  unfold Network.states
  rw [dif_pos h]

theorem good_isBgp {r : Route} (h : Good t r) : r.isBgpRoute = true := by
  obtain ⟨_, _, _, _, _, hb, hg⟩ := h
  simp [Route.isBgpRoute, hb, hg]

/-- The candidates of a router's BGP RIB for `p` are good, and as its tier holds. -/
theorem cands_good (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    {Y : Fin network.size → RouterState} {x : Input} (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k)) {pr : BgpProcess} (hpr : network.routers[i].bgp = some pr)
    {cands : Array Route}
    (hc : network.routers[i].bgpCandidates network.routers pr (network.states Y)
      (network.states Y network.routers[i].index)
      (Rib.ofRoutes (network.states Y network.routers[i].index).main) x = .ok cands) :
    ∀ y ∈ cands, y.network = p → Good t y ∧ Held i y := by
  intro y hy hyn
  have hsh := shape i
  simp only [routerShapeB, Bool.and_eq_true, Array.isEmpty_iff] at hsh
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hann⟩, _⟩, _⟩ := hsh
  rcases bgpCandidates_from hc hy with ⟨pol, mech, z, hz, hred⟩ | ⟨a, ha, _⟩ |
      ⟨l, hl, k, hk, xs, hxs, z, hz, himp⟩ | ⟨a, ha, e, hfind, himp⟩ | ⟨ys, hys, hy'⟩
  · -- Redistributed: only main-RIB routes for `p`, which are BGP routes, never redistributed.
    have hzn : z.network = p := (redistribute_network hred).symm.trans hyn
    rw [states_self] at hz
    have hzg := ((hY i).2.2 z hz hzn).1
    rw [redistribute_bgpRoute (good_isBgp hzg)] at hred
    cases hred
  · rw [hann] at ha; simp at ha
  · -- Learned from a neighbor.
    have hzn : z.network = p := (importRoute_network himp).1.symm.trans hyn
    have hlt : l.sender < network.size := by
      rcases Nat.lt_or_ge l.sender network.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hk; cases hk
    have hkk : k = network.routers[l.sender] := by
      rw [Array.getElem?_eq_getElem hlt] at hk; exact (Option.some.inj hk).symm
    subst hkk
    have hsd := sends
    simp only [Array.all_eq_true'] at hsd
    have hsd := hsd _ (Array.getElem_mem (i := i.val) i.isLt)
    simp only [sendsB, Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true',
      Array.isEmpty_iff] at hsd
    obtain ⟨⟨hadd, hgen⟩, _⟩ := hsd l hl
    let ks := network.states Y l.sender
    obtain ⟨w, hw, hwn, hwe⟩ := exports_inBlock (block := (· == p)) (U := ks.bgpBest ++ ks.main)
      hxs (fun y hy _ => Array.mem_append_left _ hy) (fun y hy _ => Array.mem_append_right _ hy)
      hadd (by rw [hgen]; simp) hz (by simp [InBlock, hzn])
    have hwn : w.network = p := by simpa [InBlock] using hwn
    have hks : ks = Y ⟨l.sender, hlt⟩ := states_of Y hlt
    have hwg : Good t w ∧ Held ⟨l.sender, hlt⟩ w := by
      rcases Array.mem_append.mp hw with hw | hw
      · rw [hks] at hw; exact (hY _).2.1 w hw hwn
      · rw [hks] at hw; exact (hY _).2.2 w hw hwn
    rcases hwe with hwe | ⟨hwb, _⟩
    · exact ⟨link_good hp h1 h8 i hl hk hwg.1 hwn hwe himp,
        link_held hp h1 h8 i hl hlt hwg.1 hwg.2 hwn hwe himp⟩
    · rw [good_isBgp hwg.1] at hwb; cases hwb
  · -- From the WAN.
    have han : a.2.network = p := (importRoute_network himp).1.symm.trans hyn
    have he := Array.mem_of_find?_eq_some hfind
    exact ⟨wan_good hp h1 h8 i (hx.2.1 a ha han) (hx.1 a ha) he himp,
      wan_held hp h1 h8 i (hx.2.1 a ha han) (hx.1 a ha) he himp⟩
  · obtain ⟨g, hg, _⟩ := aggregateRoutes_network hys y hy'
    obtain ⟨pr', hpr', _, hagg⟩ := bgp_of i
    rw [hpr'] at hpr
    cases hpr
    rw [hagg] at hg; simp at hg

/-- **Updates keep the invariant.** -/
theorem inv_of_update (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k)) : Inv p t i (network.system.update i Y x) := by
  obtain ⟨st, pr, hup, hpr, _, hbgp, hmain⟩ := update_parts (i := i) (Y := Y) (announced_nh hx)
  rw [hup]
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hpr hbgp
  have hcg := cands_good (Y := Y) hp h1 h8 i hx hY hpr hc
  have hkept : ∀ y ∈ st.bgp, y.network = p → Good t y ∧ Held i y := by
    intro y hy hyn
    have he := congrArg Prod.fst hsel
    simp only [] at he
    have hy' := he ▸ hy
    exact hcg y (mem_selectBgp (Or.inl hy')) hyn
  have hbest : ∀ y ∈ st.bgpBest, y.network = p → Good t y ∧ Held i y := by
    intro y hy hyn
    have he := congrArg Prod.snd hsel
    simp only [] at he
    have hy' := he ▸ hy
    exact hcg y (mem_selectBgp (Or.inr hy')) hyn
  refine ⟨hkept, hbest, fun y hy hyn => ?_⟩
  rw [hmain] at hy
  rcases Array.mem_append.mp (mem_mainRib hy) with hy | hy
  · exact absurd hyn (base_not_external hp i hy)
  · exact hbest y (Array.mem_filter.mp hy).1 hyn

end FatTree.Paths.K4.Trial
