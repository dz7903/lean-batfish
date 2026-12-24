import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.Helpers

/-!
# The converged predicates and the conditions of the CB-graph's edges

* `Qconn v`: the next hops of `v`'s sessions resolve in its main RIB (and `edge0_0`'s main RIB
  holds its connected route for `dst`);
* `Qsel v`: `v` selects a route for `dst`, every route it selects or puts in its main RIB for
  `dst` is a shortest one (`Short`), and one of them it sends to its neighbors.

`sel_of_link`: a router whose neighbor one step closer to `edge0_0` is in `Qsel`, and whose own
next hops resolve, reaches `Qsel` in its next update.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- Router `v`, in state `X`, sends its best path `r`. -/
def Sendable (v : Fin n) (X : RouterState) (r : Route) : Prop :=
  (Rib.ofRoutes X.main).isActive r = true ∨
    (net.routers[v].config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self)

def Qconn (v : Fin n) (X : RouterState) : Prop :=
  (∀ l ∈ net.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (v.val = 300 → ∃ x ∈ X.main, x.network = FatTree.dst ∧ x.bgp = none ∧ x.protocol = .connected)

def Qsel (v : Fin n) (X : RouterState) : Prop :=
  (∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ Short (roleOf v.val) r ∧ r.bgp.isSome = true ∧
    Sendable v X r) ∧
  (∀ r ∈ X.bgpBest, r.network = FatTree.dst → Short (roleOf v.val) r) ∧
  (∀ r ∈ X.main, r.network = FatTree.dst → Short (roleOf v.val) r)

theorem dom_of_role {ρ : Role} (h : ρ ≠ .e00) : Dominates (Iface ρ) (Short ρ) := by
  cases ρ
  · exact absurd rfl h
  · exact dom_a0
  · exact dom_e0
  · exact dom_core
  · exact dom_aP
  · exact dom_eP

theorem fin_eq {a b : Fin n} (h : a.val = b.val) : a = b := Fin.ext h

theorem down_ne {ρ σ : Role} (h : Label.down (σ, ρ) = true) : ρ ≠ .e00 := by
  intro hρ; subst hρ
  cases σ <;> simp [Label.down, Role.d] at h

theorem down_d {ρ σ : Role} (h : Label.down (σ, ρ) = true) : ρ.d = σ.d + 1 := by
  simpa [Label.down] using h

theorem mem_downLinks (v : Fin n) {l : BgpLink} (hl : l ∈ net.routers[v].bgpLinks)
    (hd : Label.down (roleOf l.sender, roleOf v.val) = true) :
    LinkSpec.mk l.sender v.val l.session false (roleOf l.sender, roleOf v.val) ∈ downLinks := by
  unfold downLinks
  exact List.mem_filter.mpr ⟨mem_links v hl, hd⟩

/-- An update keeps the route usable and within the interface: the new state's invariant. -/
theorem inv_st (v : Fin n) (Y : Fin n → RouterState) {x : Input} (hx : FatTree.Quiet net v x)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState} (heq : net.system.update v Y x = st) : Inv v st := by
  rw [← heq]; exact inv_update v Y x hx hY

set_option maxHeartbeats 1000000 in
theorem sel_of_link (v : Fin n) {l : BgpLink} (hl : l ∈ net.routers[v].bgpLinks)
    (hu : l.sender < n) (hd : Label.down (roleOf l.sender, roleOf v.val) = true)
    (Y : Fin n → RouterState) (x : Input) (hx : FatTree.Quiet net v x) (hY : ∀ w, Inv w (Y w))
    (hQu : Qsel ⟨l.sender, hu⟩ (Y ⟨l.sender, hu⟩)) (hQv : Qconn v (Y v)) :
    Qsel v (net.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  have hInv := inv_st v Y hx hY heq
  rw [heq]
  have hrole : roleOf v.val ≠ .e00 := down_ne hd
  have h300 : v.val ≠ 300 := fun h => hrole ((f_role v).mpr h)
  obtain ⟨p, hp, hagg, hmp⟩ := f_bgp v
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hold : net.states Y net.routers[v].index = Y v := by rw [f_index, states_fin]
  rw [hold] at hcands hsel
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := by rw [← hsel]
  -- (a) Every candidate is in the interface, and those heard from `u` are shortest.
  let Qv : Route → Prop := fun z => Iface (roleOf v.val) z ∧
    ((z.bgp.getD {}).receivedFrom = .ip l.session.remoteIp → Short (roleOf v.val) z)
  let Pk : Nat → Route → Prop := fun k z => Iface (roleOf k) z ∧
    (k = l.sender → Short (roleOf l.sender) z)
  have hfit : Every (FitsP blk Qv) cands := by
    refine bgpCandidates_fits (Q := Qv) (Pold := Pif v.val) (Pk := Pk) (M := fun _ _ => False)
      hcands ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [(f_noExt v).2.1]; simp
    · rw [hagg]; simp
    · intro name mech _ pol _ y hy _ z hz
      rw [redistribute_bgpRoute (iface_isBgp hrole hy).1] at hz
      cases hz
    · intro ip s hs; rw [(f_noExt v).1] at hs; simp at hs
    · exact fun l hl _ _ => (f_link v hl).2.2.1
    · intro l hl _ _; rw [(f_link v hl).2.2.2.1]; simp
    · intro l' hl' k hk y hy hin
      have h1 := send_keep v hl' hk hy.1 (inBlock_iff.mp hin)
      have h2 : SendFitsP blk (fun z => l'.sender = l.sender → Short (roleOf v.val) z) k
          l'.session.reverse net.routers[v].config l'.session y := by
        by_cases hs : l'.sender = l.sender
        · have hyS : Short (roleOf l.sender) y := hy.2 hs
          obtain ⟨hu', hkeq⟩ := sender_router hl' hk
          have hcu : k.config = cfgOf l'.sender := by rw [hkeq]; exact (cfgOf_eq _).symm
          have hcv : net.routers[v].config = cfgOf v.val := (cfgOf_eq v).symm
          rw [hcv]
          have hd' : Label.down (roleOf l'.sender, roleOf v.val) = true := by rw [hs]; exact hd
          have hdl := mem_downLinks v hl' hd'
          have hyn := inBlock_iff.mp hin
          refine (sendFitsP_of_main hcu ?_ ?_).mono fun z hz _ => hz
          · cases hb : y.bgp with
            | none => exact triple_bgp_none hb
            | some a =>
              have hvc : deliverTable.Vc (LinkSpec.mk l'.sender v.val l'.session false
                  (roleOf l'.sender, roleOf v.val)) := deliver_vc _ hdl
              have hpre : deliverTable.Pre (roleOf l'.sender, roleOf v.val) y := by
                show y.bgp.isSome = true ∧ Iface (roleOf l'.sender) y ∧
                  y.asPath.length = (roleOf l'.sender).d
                exact ⟨by simp [hb], hy.1, by rw [hs]; exact hyS⟩
              have ht : Triple (transfer (cfgOf l'.sender) (cfgOf v.val) l'.session y) True
                  (fun o => ∃ z, o = some z ∧ z.nextHop = .ip l'.session.remoteIp ∧
                    (z.bgp.getD {}).receivedFrom = .ip l'.session.remoteIp ∧
                    z.asPath.length = (roleOf v.val).d) (fun _ => False) :=
                hvc y (by intro p hp; cases hp; exact hyn) hpre
              exact triple_weaken ht fun z hz => hz.2.2
          · intro hnb
            have hg : y.generated = false := by
              have := hy.1
              cases h : roleOf l'.sender <;> rw [h] at this <;> exact this.1
            refine ⟨hg, ?_⟩
            have hb : y.bgp = none := by
              cases hb : y.bgp with
              | none => rfl
              | some a => simp [Route.isBgpRoute, hb, hg] at hnb
            have he : roleOf l'.sender = .e00 := by
              by_cases hne : roleOf l'.sender = .e00
              · exact hne
              · exact absurd (iface_isBgp hne hy.1).1 (by rw [hnb]; simp)
            have h300' : l'.sender = 300 := (f_role ⟨l'.sender, hu'⟩).mp he
            have hmm : LinkSpec.mk l'.sender v.val l'.session true
                (roleOf l'.sender, roleOf v.val) ∈ mainLinks := by
              unfold mainLinks
              simp only [List.mem_filterMap]
              exact ⟨_, mem_links v hl', by simp [h300']⟩
            have hvc : mainTable.Vc (LinkSpec.mk l'.sender v.val l'.session true
                (roleOf l'.sender, roleOf v.val)) := main_vc _ hmm
            have hpre : mainTable.Pre (roleOf l'.sender, roleOf v.val) y := by
              show y.bgp = none ∧ Iface (roleOf l'.sender) y
              exact ⟨hb, hy.1⟩
            have ht : Triple (transferMain (cfgOf l'.sender) (cfgOf v.val) l'.session y) True
                (fun o => ∀ z, o = some z → Iface (roleOf v.val) z ∧
                  (z.bgp.getD {}).receivedFrom = .ip l'.session.remoteIp ∧
                  z.asPath.length = (roleOf v.val).d) (fun _ => True) :=
              hvc y (by intro p hp; cases hp; exact hyn) hpre
            exact triple_mono ht (fun o h z hz => (h z hz).2.2)
        · exact ⟨fun _ _ _ _ _ h => absurd h hs, fun _ _ _ _ _ _ h => absurd h hs⟩
      refine (SendFitsP.and h1 h2).mono ?_
      intro z ⟨⟨hI, hrf⟩, hS⟩
      refine ⟨hI, fun hrf' => hS ?_⟩
      have hip : l'.session.remoteIp = l.session.remoteIp := by
        rw [hrf] at hrf'; exact ReceivedFrom.ip.inj hrf'
      exact (f_link v hl').2.2.2.2.2 l hl hip
    · intro y hy hin
      exact (Every.ofKeepsP (hY v).1).1 y hy hin
    · intro a ha; rw [hx] at ha; simp at ha
    · intro l' hl' y hy hin
      have hu' := (f_link v hl').1
      rw [states_lt Y hu'] at hy
      refine ⟨(Every.ofKeepsP (hY _).1).1 y hy hin, fun hs => ?_⟩
      have e : (⟨l'.sender, hu'⟩ : Fin n) = ⟨l.sender, hu⟩ := fin_eq hs
      rw [e] at hy
      exact hQu.2.2 y hy (inBlock_iff.mp hin)
    · intro l' hl' y hy hin
      have hu' := (f_link v hl').1
      rw [states_lt Y hu'] at hy
      refine ⟨(Every.ofKeepsP (hY _).1).2.2.1 y hy hin, fun hs => ?_⟩
      have e : (⟨l'.sender, hu'⟩ : Fin n) = ⟨l.sender, hu⟩ := fin_eq hs
      rw [e] at hy
      exact hQu.2.1 y hy (inBlock_iff.mp hin)
  -- (b) A shortest candidate heard from `u`.
  have hS : ∃ s ∈ cands, s.network = FatTree.dst ∧ Short (roleOf v.val) s := by
    obtain ⟨r, hr, hrn, hrS, hrb, hrsend⟩ := hQu.1
    have hdl := mem_downLinks v hl hd
    have hvc : deliverTable.Vc (LinkSpec.mk l.sender v.val l.session false
        (roleOf l.sender, roleOf v.val)) := deliver_vc _ hdl
    have hrI : Iface (roleOf l.sender) r :=
      (Every.ofKeepsP (hY ⟨l.sender, hu⟩).1).2.2.1 r hr (inBlock_iff.mpr hrn)
    have hpre : deliverTable.Pre (roleOf l.sender, roleOf v.val) r := by
      show r.bgp.isSome = true ∧ Iface (roleOf l.sender) r ∧ r.asPath.length = (roleOf l.sender).d
      exact ⟨hrb, hrI, hrS⟩
    have ht : Triple (transfer (cfgOf l.sender) (cfgOf v.val) l.session r) True
        (fun o => ∃ z, o = some z ∧ z.nextHop = .ip l.session.remoteIp ∧
          (z.bgp.getD {}).receivedFrom = .ip l.session.remoteIp ∧
          z.asPath.length = (roleOf v.val).d) (fun _ => False) :=
      hvc r (by intro p hp; cases hp; exact hrn) hpre
    obtain ⟨e, he, z, hz, hznh, hzrf, _⟩ := through_of_triple ht
    have hk : net.routers[l.sender]? = some net.routers[(⟨l.sender, hu⟩ : Fin n)] :=
      Array.getElem?_eq_getElem hu
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
    obtain ⟨pu, hpu, _, _⟩ := f_bgp ⟨l.sender, hu⟩
    have hr' : r ∈ (net.states Y l.sender).bgpBest := by rw [states_lt Y hu]; exact hr
    have hkeep : (Rib.ofRoutes (net.states Y l.sender).main).isActive r = true ∨
        (net.routers[(⟨l.sender, hu⟩ : Fin n)].config.exportBgpFromBgpRib = true ∧
          r.bgp.map (·.receivedFrom) = some .self) := by
      rw [states_lt Y hu]; exact hrsend
    have he' : Bgp.exportRoute net.routers[(⟨l.sender, hu⟩ : Fin n)].config l.session.reverse r =
        .ok (some e) := by rw [← cfgOf_eq]; exact he
    have hex := exports_mem' hxs hpu (f_link v hl).2.2.1 hr' hkeep he'
    have hz' : Bgp.importRoute net.routers[v].config l.session e = .ok (some z) := by
      rw [← cfgOf_eq]; exact hz
    have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
      unfold resolvedIn; rw [hznh]; simp [hQv.1 l hl]
    obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z hz' hres
    simp only [sourceKey, Prod.mk.injEq] at hyk
    obtain ⟨hyn, hyrf, _⟩ := hyk
    have hzn : z.network = FatTree.dst := by
      rw [(LeanBatfish.Reasoning.importRoute_network hz).1, (LeanBatfish.Reasoning.exportRoute_network he).1, hrn]
    have hyrf' : (y.bgp.getD {}).receivedFrom = .ip l.session.remoteIp := by
      cases hzb : z.bgp with
      | none => rw [hzb] at hzrf; simp at hzrf
      | some b =>
        rw [hzb] at hzrf hyrf
        cases hyb : y.bgp with
        | none => rw [hyb] at hyrf; simp at hyrf
        | some b' =>
          rw [hyb] at hyrf
          simp only [Option.map_some, Option.some.injEq] at hyrf
          simp only [Option.getD_some] at hzrf ⊢
          rw [hyrf]; exact hzrf
    have hyQ := hfit y hy (inBlock_iff.mpr (hyn.trans hzn))
    exact ⟨y, hy, hyn.trans hzn, hyQ.2 hyrf'⟩
  -- (c) Every best path for `dst` is a shortest one.
  have hall : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → Short (roleOf v.val) b := by
    rw [hbest]
    obtain ⟨s, hs, hsn, hsS⟩ := hS
    exact selectBgp_dominant_of (fun c hc hcn => (hfit c hc (inBlock_iff.mpr hcn)).1)
      (fun c hc => (iface_learned hrole hc).1) ⟨s, hs, hsn, hsS⟩ (dom_of_role hrole)
  -- (d) The main RIB.
  obtain ⟨others, hothers, hmain'⟩ := step_main_blockP hst (blockRouterP v)
    (by
      have hb := (f_base v).1
      rw [Array.all_eq_true']
      intro y hy
      simp only [outsideB, blk, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hyn
      exact h300 (hb y hy hyn).1)
    (by rw [f_index, states_fin]; exact (hY v).1)
    (by intro l hl; rw [(f_noIgp v).2.2.1] at hl; simp at hl)
    (by intro l hl; rw [(f_noIgp v).2.2.2.1] at hl; simp at hl)
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hp] at hmain'
  simp only [hexp] at hmain'
  have hmainS : ∀ r ∈ st.main, r.network = FatTree.dst → Short (roleOf v.val) r := by
    intro r hr hrn
    rw [hmain'] at hr
    rcases Array.mem_append.mp (mem_mainRib hr) with h | h
    · exact absurd (inBlock_iff.mpr hrn) (hothers r h)
    · exact hall r (Array.mem_filter.mp h).1 hrn
  -- Conclusion.
  obtain ⟨s, hs, hsn, _⟩ := hS
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hs
  rw [← hbest] at hb
  have hbn' : b.network = FatTree.dst := hbn.trans hsn
  have hbI : Iface (roleOf v.val) b := (Every.ofKeepsP hInv.1).2.2.1 b hb (inBlock_iff.mpr hbn')
  have hbnr := (iface_learned hrole hbI).2
  refine ⟨⟨b, hb, hbn', hall b hb hbn', (iface_isBgp hrole hbI).2, Or.inl ?_⟩, hall, hmainS⟩
  rw [hmain']
  apply isActive_mainRib
  apply mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩))
    hbnr
  intro y hy hyn _
  rcases Array.mem_append.mp hy with h | h
  · exact absurd (inBlock_iff.mpr (hyn.trans hbn')) (hothers y h)
  · rw [hbest] at hb
    have hy' := (Array.mem_filter.mp h).1
    rw [hbest] at hy'
    exact selectBgp_unique hy' hb hyn

end FatTree.Plain.K20.Sol
