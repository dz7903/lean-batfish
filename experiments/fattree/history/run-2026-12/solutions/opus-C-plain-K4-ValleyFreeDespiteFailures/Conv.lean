import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.VcCarry
import experiments.fattree.runs.trial.Lemmas

/-!
# The converged predicates and the conditions of the CB-graph

* `Base v`: the main RIB of `v` holds its base routes (connected routes), so that the next hops
  of its neighbors resolve. A CB-root of every router.
* `Conv v`: every route of `v` for the destination, in its main RIB and best paths, is a
  shortest one (`dist v` long), and `v` selects one, which it exports. A CB-root of
  `edge0_0`, and a CB-edge from `u` to `v` for each link with `dist v = dist u + 1`.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Reasoning Std.WP

def Base (v : Fin network.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ network.routers[v].base, b ∈ mainRib rs

def Conv (v : Fin network.size) (x : RouterState) : Prop :=
  Every (FitsP blk (ShortD (dist v.val))) x.main ∧ Every (FitsP blk (ShortD (dist v.val))) x.bgpBest ∧
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ (∃ a, r.bgp = some a) ∧
    ((r.bgp.map (·.receivedFrom)) == some .self || (Rib.ofRoutes x.main).isActive r) = true

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states]

theorem base_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) : Base v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  rw [heq]
  obtain ⟨_, _, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun b hb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := base_zero v b hb
  exact mem_mainRib_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hb))))) h1 h2 h3

theorem resolved_of_base {v : Fin network.size} {x : RouterState} (hB : Base v x) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) {z : Route} (hz : z.nextHop = .ip l.session.remoteIp) :
    resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hrs, hbase⟩ := hB
  obtain ⟨b, hb, hf, hn⟩ := resolve_checks v l hl
  unfold resolvedIn
  rw [hz]
  simp only [Bool.or_eq_true, beq_iff_eq]
  right
  rw [hrs]
  exact resolvable_mainRib (hbase b hb) hf b.network.len.isLt hn

theorem dist12 : dist 12 = 0 := rfl

theorem recv_eq {ip1 ip2 : Ip} {z : Route} (h1 : RecvFrom ip1 z) (h2 : RecvFrom ip2 z) : ip1 = ip2 := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  rw [ha] at hb; cases hb
  rw [h1] at h2; cases h2; rfl

theorem inBlock_of {x : Route} (h : x.network = FatTree.dst) : InBlock blk x := by
  simp [InBlock, blk, h]

theorem fin_of_sender {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size := by
  rw [size_eq]; exact (link_checks v l hl).1

theorem fits_short {v : Nat} {x : Route} (hP : FitsP blk (P v) x) (hS : FitsP blk (ShortD (dist v)) x) :
    FitsP blk (fun z => P v z ∧ z.asPath.length = dist v) x :=
  fun hin => ⟨hP hin, hS hin⟩

/-- **The CB-edge from `u` to `v`**: once `u` has converged and `v`'s connected routes are in its
main RIB, an update of `v` converges. -/
theorem edge_conv {u v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hlu : l.sender = u.val) (hd : dist v.val = dist u.val + 1)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hQu : Conv u (Y u)) (hB : Base v (Y v)) :
    Conv v (network.system.update v Y x) := by
  have hx' : x = #[] := hx
  have hv12 : v.val ≠ 12 := by intro h; rw [h, dist12] at hd; omega
  have hidx := idx_eq v
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  have hInvSt : Inv v st := heq ▸ inv_update v Y x hx hY
  rw [heq]
  obtain ⟨_, _, _, _, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨p, hp, hagg, hmp⟩ := bgp_checks v
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  rw [hidx, states_fin] at hc hres
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hres]
  -- Every candidate is in `v`'s interface, and as short as can be if it came from `u`.
  let Qv : Route → Prop := fun z => P v.val z ∧ (RecvFrom l.session.remoteIp z → z.asPath.length = dist v.val)
  have hcf : Every (FitsP blk Qv) cands := by
    refine bgpCandidates_fits (Pold := P v.val)
      (Pk := fun w => if w = u.val then (fun z => P w z ∧ z.asPath.length = dist w) else P w)
      (M := fun _ _ => False) hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := (proc_checks v).2.2.2.2.1; simp only [Fin.getElem_fin] at this ⊢; simp [this]
    · simp [hagg]
    · intro name mech _ pol _ y hy hin
      rw [P_of_ne hv12] at hy
      exact fitsOptP_none (redistribute_bgp (learned_isBgp hy))
    · intro ip s h
      have := (proc_checks v).2.2.2.2.2.1; simp only [Fin.getElem_fin] at this h; simp [this] at h
    · exact fun l' hl' _ _ => (link_checks v l' hl').2.2.1
    · exact fun l' hl' _ _ => (link_checks v l' hl').2.2.2
    · intro l' hl' k hk y hy hin
      by_cases hw : l'.sender = u.val
      · rw [if_pos hw] at hy
        rw [config_eq v]
        refine sendFitsP_of_main (config_eq' hk) ?_ ?_
        · cases hb : y.bgp with
          | none => exact triple_bgp_none hb
          | some a =>
            have hmem : LinkSpec.mk l'.sender v.val l'.session false (l'.sender, v.val) ∈ carryTable.links :=
              List.mem_map.mpr ⟨(l'.sender, v.val, l'.session),
                List.mem_filter.mpr ⟨mem_bgpLinkSpecs hl', by simp [hw, hd]⟩, rfl⟩
            have ht := carry_vc _ hmem y (fun p hp => by cases hp; exact net_of_inBlock hin)
              ⟨hy.1, hy.2, by simp [hb]⟩
            exact triple_weaken ht (fun z hz => ⟨hz.1, fun _ => hz.2.1⟩)
        · intro hnb
          by_cases hu12 : l'.sender = 12
          · have hx12 : Origin y := by have := hy.1; rw [hu12] at this; exact this
            obtain ⟨-, -, hg, hb⟩ := hx12
            have hbn : y.bgp = none := by
              rcases hb with hb | ⟨a, ha, -⟩
              · exact hb
              · simp [Route.isBgpRoute, ha, hg] at hnb
            refine ⟨hg, ?_⟩
            have hmem : LinkSpec.mk l'.sender v.val l'.session true (l'.sender, v.val, true) ∈ invTable.links := by
              refine List.mem_append_right _ (List.mem_map.mpr ⟨(l'.sender, v.val, l'.session), ?_, rfl⟩)
              exact List.mem_filter.mpr ⟨mem_bgpLinkSpecs hl', by simp [hu12]⟩
            exact triple_mono (inv_vc _ hmem y (fun p hp => by cases hp; exact net_of_inBlock hin)
              ⟨hy.1, by simp [hbn]⟩) (fun o h z hz => ⟨(h z hz).1, fun _ => (h z hz).2.2 rfl⟩)
          · have := hy.1
            rw [P_of_ne hu12] at this
            rw [learned_isBgp this] at hnb; cases hnb
      · rw [if_neg hw] at hy
        exact (send_fits hl' hk y hy hin).mono (fun z hz => ⟨hz.1, fun hr =>
          absurd (ip_distinct v l' hl' l hl (recv_eq hz.2 hr)) (by rw [hlu]; exact hw)⟩)
    · exact (Every.ofKeepsP (hY v)).1
    · simp [hx']
    · intro l' hl'
      have hw' : network.states Y l'.sender = Y ⟨l'.sender, fin_of_sender hl'⟩ := states_fin Y ⟨l'.sender, fin_of_sender hl'⟩
      rw [hw']
      by_cases hw : l'.sender = u.val
      · simp only [if_pos hw]
        have hu : (⟨l'.sender, fin_of_sender hl'⟩ : Fin network.size) = u := Fin.ext hw
        rw [hu, hw]
        intro y hy
        exact fits_short ((Every.ofKeepsP (hY u)).1 y hy) (hQu.1 y hy)
      · simp only [if_neg hw]
        exact (Every.ofKeepsP (hY _)).1
    · intro l' hl'
      have hw' : network.states Y l'.sender = Y ⟨l'.sender, fin_of_sender hl'⟩ := states_fin Y ⟨l'.sender, fin_of_sender hl'⟩
      rw [hw']
      by_cases hw : l'.sender = u.val
      · simp only [if_pos hw]
        have hu : (⟨l'.sender, fin_of_sender hl'⟩ : Fin network.size) = u := Fin.ext hw
        rw [hu, hw]
        intro y hy
        exact fits_short ((Every.ofKeepsP (hY u)).2.2.1 y hy) (hQu.2.1 y hy)
      · simp only [if_neg hw]
        exact (Every.ofKeepsP (hY _)).2.2.1
  -- `u` sends its shortest route, which `v` takes as a candidate.
  obtain ⟨r0, hr0, hr0n, ⟨a0, ha0⟩, hkeep⟩ := hQu.2.2
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hlu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hP0 : P u.val r0 := (Every.ofKeepsP (hY u)).2.2.1 r0 hr0 (inBlock_of hr0n)
  have hL0 : r0.asPath.length = dist u.val := hQu.2.1 r0 hr0 (inBlock_of hr0n)
  have hmemc : LinkSpec.mk l.sender v.val l.session false (l.sender, v.val) ∈ carryTable.links :=
    List.mem_map.mpr ⟨(l.sender, v.val, l.session),
      List.mem_filter.mpr ⟨mem_bgpLinkSpecs hl, by simp [hlu, hd]⟩, rfl⟩
  have ht := carry_vc _ hmemc r0 (fun p hp => by cases hp; exact hr0n)
    ⟨by rw [hlu]; exact hP0, by rw [hlu]; exact hL0, by simp [ha0]⟩
  obtain ⟨e, he, z, hz, hzP, hzL, hzR, hzN⟩ := through_of_triple ht
  obtain ⟨pu, hpu, -, -⟩ := bgp_checks u
  have hexp : e ∈ xs := by
    refine exports_mem' hxs hpu (link_checks v l hl).2.2.1 (by rw [hlu, states_fin]; exact hr0) ?_
      (by rw [config_eq u, ← hlu]; exact he)
    have hfb := (proc_checks u).2.2.2.2.2.2
    simp only [Fin.getElem_fin] at hfb
    rw [hlu, states_fin]
    simp only [Bool.or_eq_true] at hkeep ⊢
    rcases hkeep with h | h
    · left; left; right
      simp only [Fin.getElem_fin, hfb, Bool.true_and]
      exact h
    · right; exact h
  obtain ⟨y, hy, hsk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexp z
    (by rw [config_eq v]; exact hz) (resolved_of_base hB hl hzN)
  have hzn : z.network = FatTree.dst :=
    (importRoute_network hz).1.trans ((exportRoute_network he).1.trans hr0n)
  simp only [sourceKey, Prod.mk.injEq] at hsk
  obtain ⟨hyn, hyr, -⟩ := hsk
  have hyR : RecvFrom l.session.remoteIp y := by
    obtain ⟨az, haz, hazr⟩ := hzR
    rw [haz] at hyr
    simp only [Option.map_some] at hyr
    obtain ⟨ay, hay, hayr⟩ := Option.map_eq_some_iff.mp hyr
    exact ⟨ay, hay, hayr.trans hazr⟩
  have hyS : y.asPath.length = dist v.val := ((hcf y hy (inBlock_of (hyn.trans hzn))).2 hyR)
  -- The shortest candidates win.
  have hdom : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → ShortD (dist v.val) b := by
    rw [hbest]
    refine selectBgp_dominant_of (C := LearnedD (dist v.val)) (fun c hc' hcn => ?_) ?_
      ⟨y, hy, hyn.trans hzn, hyS⟩ (dominates_short _)
    · have := (hcf c hc' (inBlock_of hcn)).1
      rw [P_of_ne hv12] at this
      obtain ⟨a, ha, hpr, -, -, hw, hlp, hm, -, hle, -⟩ := this
      exact ⟨a, ha, hpr, hw, hlp, hm, hle⟩
    · intro c ⟨a, ha, _, _, _, hm, _⟩
      simp [ha, BgpAttrs.isTrackableLocal, hm]
  -- What the main RIB holds for the destination is selected.
  have hInvOld : KeepsBlockP blk (P network.routers[v].index) (network.states Y network.routers[v].index) := by
    rw [hidx]; exact states_inv hY _
  have hbase' : network.routers[v].base.all (outsideB blk ·.network) = true := by
    have := base_checks v; rw [if_neg hv12] at this; exact this
  obtain ⟨others, hout, hmain⟩ := step_main_blockP hst (blockRouter v) hbase' hInvOld
    (fun l' _ => states_inv hY _) (fun l' _ => states_inv hY _)
  have hexposed : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  rw [hp] at hmain
  simp only [hexposed] at hmain
  have hInvSt' := Every.ofKeepsP hInvSt
  refine ⟨?_, fun b hb hin => hdom b hb (net_of_inBlock hin), ?_⟩
  · intro b hb hin
    rw [hmain] at hb
    rcases Array.mem_append.mp (mem_mainRib hb) with h | h
    · exact absurd hin (hout b h)
    · exact hdom b (Array.mem_filter.mp h).1 (net_of_inBlock hin)
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
      (old := (Y v).bgp) hy
    rw [← hbest] at hb
    have hbdst : b.network = FatTree.dst := hbn.trans (hyn.trans hzn)
    have hbL : Learned v.val b := by
      have := hInvSt'.2.2.1 b hb (inBlock_of hbdst)
      rw [P_of_ne hv12] at this; exact this
    obtain ⟨ab, hab, -, hnr, -⟩ := hbL
    refine ⟨b, hb, hbdst, ⟨ab, hab⟩, ?_⟩
    have hbm : b ∈ st.main := by
      rw [hmain]
      refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩))
        hnr (fun y' hy' hy'n _ => ?_)
      rcases Array.mem_append.mp hy' with h | h
      · exact absurd (inBlock_of (hy'n.trans hbdst)) (hout y' h)
      · have hy'b := (Array.mem_filter.mp h).1
        rw [hbest] at hy'b hb
        exact best_unique hy'b hb hy'n
    simp only [Bool.or_eq_true]
    right
    rw [hmain] at hbm ⊢
    exact isActive_mainRib hbm

theorem origin_length {z : Route} (h : Origin z) : z.asPath.length = 0 := by
  have := (AsPath.render_eq_empty_iff z.asPath).mp h.1
  rw [this]; rfl

/-- **The CB-root of `edge0_0`**: once its connected route is in its main RIB, an update of
`edge0_0` selects a route for the destination, which it originated. -/
theorem origin_conv {v : Fin network.size} (h12 : v.val = 12)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hB : Base v (Y v)) :
    Conv v (network.system.update v Y x) := by
  have hx' : x = #[] := hx
  have hidx := idx_eq v
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  have hInvSt : Inv v st := heq ▸ inv_update v Y x hx hY
  rw [heq]
  have hInvSt' := Every.ofKeepsP hInvSt
  simp only [Inv, h12] at hInvSt'
  obtain ⟨_, _, _, _, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨p, hp, hagg, hmp⟩ := bgp_checks v
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  rw [hidx, states_fin] at hc hres
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hres]
  rw [bgp12 v h12] at hp
  cases hp
  obtain ⟨h2, h3, h4⟩ := proc12_facts
  -- Every candidate is originated by `edge0_0`, with BGP attributes.
  have hcf : Every (FitsP blk (fun z => P 12 z ∧ ∃ a, z.bgp = some a)) cands := by
    refine bgpCandidates_fits (Pold := P 12) (Pk := P) (M := fun _ _ => False) hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := (proc_checks v).2.2.2.2.1; simp only [Fin.getElem_fin] at this ⊢; simp [this]
    · simp [hagg]
    · intro name mech hmem pol hpol y hy hin
      by_cases hyb : y.isBgpRoute = true
      · exact fitsOptP_none (redistribute_bgp hyb)
      obtain ⟨-, -, hg, hb⟩ := hy
      have hbn : y.bgp = none := by
        rcases hb with hb | ⟨a, ha, -⟩
        · exact hb
        · simp [Route.isBgpRoute, ha, hg] at hyb
      simp only [bgpOrigination, (proc_checks v).2.2.2.2.2.2, ite_true, h2, h3, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rw [config_eq v, h12] at hpol ⊢
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Option.bind_some, h4, Option.some.injEq] at hpol
        subst hpol
        intro z hz _
        exact of_triple (orig_fits y (net_of_inBlock hin) hbn) hz z rfl
      · simp at hpol
    · intro ip s h
      have := (proc_checks v).2.2.2.2.2.1; simp only [Fin.getElem_fin] at this h; simp [this] at h
    · exact fun l' hl' _ _ => (link_checks v l' hl').2.2.1
    · exact fun l' hl' _ _ => (link_checks v l' hl').2.2.2
    · intro l' hl' k hk y hy hin
      refine (send_fits hl' hk y hy hin).mono (fun z hz => ⟨by rw [← h12]; exact hz.1, ?_⟩)
      obtain ⟨a, ha, -⟩ := hz.2
      exact ⟨a, ha⟩
    · have := (Every.ofKeepsP (hY v)).1; simp only [h12] at this; exact this
    · simp [hx']
    · exact fun l' _ => (Every.ofKeepsP (states_inv hY _)).1
    · exact fun l' _ => (Every.ofKeepsP (states_inv hY _)).2.2.1
  -- `edge0_0` originates its connected route, a candidate for the destination.
  obtain ⟨c0, hc0, hc0n, hc0b, hc0p, hc0g⟩ := base12 v h12
  obtain ⟨rs, hrs, hbase⟩ := hB
  have hc0m : c0 ∈ (Y v).main := by rw [hrs]; exact hbase c0 hc0
  obtain ⟨o0, ho0, z0, rfl, hz0n⟩ := of_triple_ok (orig_some c0 hc0n hc0b hc0p hc0g)
  have hz0 : ∃ y ∈ cands, y.network = FatTree.dst := by
    have hc' := hc
    unfold Router.bgpCandidates at hc'
    obtain ⟨originated, horig, hc'⟩ := bind_ok hc'
    obtain ⟨announced, -, hc'⟩ := bind_ok hc'
    obtain ⟨received, -, hc'⟩ := bind_ok hc'
    obtain ⟨external, -, hc'⟩ := bind_ok hc'
    obtain ⟨aggs, -, hc'⟩ := bind_ok hc'
    simp only [pure, Except.pure, Except.ok.injEq] at hc'
    have hx0 : (proc12.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if network.routers[v].config.exportBgpFromBgpRib then
          [(proc12.redistributionPolicy, OriginMechanism.redistribute), (proc12.independentNetworkPolicy, .network)]
        else [(proc12.redistributionPolicy, .redistribute)]) := by
      split <;> simp
    obtain ⟨zs, hzs⟩ := collect_each horig hx0
    have hmemo : z0 ∈ originated := by
      refine collect_mem horig hx0 hzs ?_
      revert hzs
      rw [h2, config_eq v, h12]
      simp only [Option.bind_some, h4]
      intro hzs
      refine collect_mem hzs (Array.mem_toList_iff.mpr hc0m) (zs := #[z0]) ?_ (Array.mem_singleton.mpr rfl)
      simp [ho0, bind, Except.bind, pure, Except.pure]
    obtain ⟨y1, hy1, hy1n⟩ := localBest_exists proc12 hmemo
    subst hc'
    obtain ⟨y, hy, hsk⟩ := evictSameSource_source
      (Array.mem_append_left aggs (Array.mem_append_left _ hy1))
    simp only [sourceKey, Prod.mk.injEq] at hsk
    exact ⟨y, hy, hsk.1.trans (hy1n.trans hz0n)⟩
  obtain ⟨y, hy, hyn⟩ := hz0
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings proc12)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← hbest] at hb
  have hbdst : b.network = FatTree.dst := hbn.trans hyn
  obtain ⟨hbO, ab, hab⟩ := hcf b hbc (inBlock_of hbdst)
  have hrf : ab.receivedFrom = .self := by
    obtain ⟨-, -, -, hb'⟩ := hbO
    rcases hb' with h | ⟨a, ha, hrf, -⟩
    · rw [hab] at h; cases h
    · rw [hab] at ha; cases ha; exact hrf
  unfold Conv
  rw [h12]
  refine ⟨fun z hz hin => origin_length (hInvSt'.1 z hz hin),
    fun z hz hin => origin_length (hInvSt'.2.2.1 z hz hin), b, hb, hbdst, ⟨ab, hab⟩, ?_⟩
  simp [hab, hrf]

end FatTree.Plain.K4.Sol
