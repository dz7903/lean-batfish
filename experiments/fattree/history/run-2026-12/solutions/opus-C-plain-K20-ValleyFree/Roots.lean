import experiments.fattree.runs.trial.Edge

/-!
# The conditions of the CB-graph's roots

* `conn_update`: after any update, a router's next hops resolve (its connected routes are in its
  main RIB), and `edge0_0`'s main RIB holds its connected route for `dst`;
* `sel300_update`: `edge0_0`, whose main RIB holds its connected route for `dst`, originates and
  selects a route for `dst` with the empty AS path.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem resolvable_of_mem {rs : Array Route} {y : Route} (hy : y ∈ rs) (hnr : y.nonRouting = false)
    {ip : Ip} (hyn : y.network = Prefix.make ip ⟨31, by decide⟩)
    (hf : ∀ y' ∈ mainRib rs, y'.nonForwarding = false) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty ⟨y, hy, hyn, hnr⟩
  exact resolvable_mainRib hy' (hf y' hy') (by decide) hy'n

theorem conn_update (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : FatTree.Quiet net v x) (hY : ∀ w, Inv w (Y w)) :
    Qconn v (net.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  have hInv := inv_st v Y hx hY heq
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hf : ∀ y' ∈ st.main, y'.nonForwarding = false := fun y' hy' =>
    (AllFwd.tables hInv.2).1 y' hy'
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨y, hy, hynr, hyn⟩ := (f_link v hl).2.2.2.2.1
    rw [hmain] at hf ⊢
    exact resolvable_of_mem (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hy))))) hynr hyn hf
  · intro h300
    obtain ⟨y, hy, hyn⟩ := (f_base v).2 h300
    have hynr := ((f_base v).1 y hy hyn).2.2.2.2
    have hex : ∃ y' ∈ st.main, y'.network = FatTree.dst := by
      rw [hmain]; exact mainRib_nonempty ⟨y, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hy)))), hyn, hynr⟩
    obtain ⟨y', hy'm, hy'n⟩ := hex
    have hI : Iface (roleOf v.val) y' := (Every.ofKeepsP hInv.1).1 y' hy'm (inBlock_iff.mpr hy'n)
    rw [(f_role v).mpr h300] at hI
    have hnr : y'.nonRouting = false := by
      rw [hmain] at hy'm; exact mainRib_routing hy'm
    have hb : y'.bgp = none := by
      rcases hI.2.2.2.2.1 with h | h
      · exact h
      · rw [hnr] at h; cases h
    exact ⟨y', hy'm, hy'n, hb, hI.2.2.2.1 hb⟩

theorem e300_lt : 300 < n := by show 300 < net.size; rw [net_eq, size_eq]; decide

/-- `edge0_0`. -/
def e300 : Fin n := ⟨300, e300_lt⟩

set_option maxHeartbeats 1000000 in
theorem sel300_update (Y : Fin n → RouterState) (x : Input) (hx : FatTree.Quiet net e300 x)
    (hY : ∀ w, Inv w (Y w)) (hQ : Qconn e300 (Y e300)) :
    Qsel e300 (net.system.update e300 Y x) := by
  have h300 : e300.val = 300 := rfl
  have hrole : roleOf e300.val = .e00 := (f_role e300).mpr h300
  obtain ⟨st, hst, heq⟩ := update_eq e300 Y hx
  have hInv := inv_st e300 Y hx hY heq
  rw [heq]
  obtain ⟨p, hp, hagg, _⟩ := f_bgp e300
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hold : net.states Y net.routers[e300].index = Y e300 := by rw [f_index, states_fin]
  rw [hold] at hcands hsel
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e300).main)
      (Y e300).bgp cands).2 := by rw [← hsel]
  -- Every candidate is in the interface and a BGP route.
  have hfit : Every (FitsP blk (fun z => Iface .e00 z ∧ z.bgp.isSome = true)) cands := by
    refine bgpCandidates_fits (Pold := Pif e300.val) (Pk := Pif) (M := fun _ _ => False)
      hcands ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [(f_noExt e300).2.1]; simp
    · rw [hagg]; simp
    · intro name mech hmem pol hpol y hy hin z hz _
      obtain ⟨hr, hi⟩ := red300' h300 hp
      have hexp := (f_cfg e300).1
      simp only [bgpOrigination, hexp, ↓reduceIte, hr, hi, List.mem_cons, Prod.mk.injEq,
        List.mem_nil_iff, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Option.bind_some, redPolicy' h300, Option.some.injEq] at hpol
        subst hpol
        unfold Pif at hy
        rw [hrole] at hy
        exact of_triple (red_fits _ (f_cfg e300).2 p y hy (inBlock_iff.mp hin)) hz z rfl
      · simp at hpol
    · intro ip s hs; rw [(f_noExt e300).1] at hs; simp at hs
    · exact fun l hl _ _ => (f_link e300 hl).2.2.1
    · intro l hl _ _; rw [(f_link e300 hl).2.2.2.1]; simp
    · intro l hl k hk y hy hin
      refine (send_keep e300 hl hk hy (inBlock_iff.mp hin)).mono ?_
      intro z ⟨hI, hrf⟩
      rw [hrole] at hI
      have := hI.2.2.1
      rw [hrf] at this
      cases this
    · intro y hy hin
      exact (Every.ofKeepsP (hY e300).1).1 y hy hin
    · intro a ha; rw [hx] at ha; simp at ha
    · intro l hl y hy hin
      have hu := (f_link e300 hl).1
      rw [states_lt Y hu] at hy
      exact (Every.ofKeepsP (hY _).1).1 y hy hin
    · intro l hl y hy hin
      have hu := (f_link e300 hl).1
      rw [states_lt Y hu] at hy
      exact (Every.ofKeepsP (hY _).1).2.2.1 y hy hin
  -- A candidate for `dst`: the redistribution of the connected route.
  have hc : ∃ c ∈ cands, c.network = FatTree.dst := by
    obtain ⟨x0, hx0, hx0n, hx0b, hx0p⟩ := hQ.2 h300
    obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok (red_some net.routers[e300].config
      (f_cfg e300).2 p x0 hx0n hx0b hx0p)
    obtain ⟨hr, _⟩ := red300' h300 hp
    have hexp := (f_cfg e300).1
    have hcands' := hcands
    unfold Router.bgpCandidates at hcands'
    simp only [hexp, ↓reduceIte] at hcands'
    obtain ⟨originated, horig, h⟩ := bind_ok hcands'
    obtain ⟨announced, _, h⟩ := bind_ok h
    obtain ⟨received, _, h⟩ := bind_ok h
    obtain ⟨external, _, h⟩ := bind_ok h
    obtain ⟨aggs, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    have hm : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)] := by simp
    obtain ⟨zs, hzs⟩ := collect_each horig hm
    have hzs' := hzs
    simp only [hr, Option.bind_some, redPolicy' h300] at hzs'
    have hz0 : z ∈ zs := by
      refine collect_mem hzs' (x := x0) (Array.mem_toList_iff.mpr hx0) (zs := #[z]) ?_ (by simp)
      rw [ho]; rfl
    have hzo : z ∈ originated := collect_mem horig hm hzs hz0
    obtain ⟨y, hy, hyn⟩ := localBest_network p hzo
    rw [← h]
    obtain ⟨y', hy', hy'k⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ hy))
    simp only [sourceKey, Prod.mk.injEq] at hy'k
    exact ⟨y', hy', hy'k.1.trans (hyn.trans hzn)⟩
  obtain ⟨c, hcm, hcn⟩ := hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e300).main) (old := (Y e300).bgp) hcm
  have hb' : b ∈ st.bgpBest := by rw [hbest]; exact hb
  have hbn' : b.network = FatTree.dst := hbn.trans hcn
  have hbQ := hfit b (mem_selectBgp (Or.inr hb)) (inBlock_iff.mpr hbn')
  have hshort : ∀ r, Iface (roleOf e300.val) r → Short (roleOf e300.val) r := by
    intro r hr
    rw [hrole] at hr ⊢
    show r.asPath.length = 0
    rw [iface_e00_path hr]; rfl
  refine ⟨⟨b, hb', hbn', ?_, hbQ.2, Or.inr ⟨(f_cfg e300).1, ?_⟩⟩, ?_, ?_⟩
  · rw [← hrole] at hbQ; exact hshort b hbQ.1
  · have hrf := hbQ.1.2.2.1
    cases hbb : b.bgp with
    | none => have h2 := hbQ.2; rw [hbb] at h2; simp at h2
    | some a => rw [hbb] at hrf; simp only [Option.getD_some] at hrf; simp [hrf]
  · intro r hr hrn
    exact hshort r ((Every.ofKeepsP hInv.1).2.2.1 r hr (inBlock_iff.mpr hrn))
  · intro r hr hrn
    exact hshort r ((Every.ofKeepsP hInv.1).1 r hr (inBlock_iff.mpr hrn))

end FatTree.Plain.K20.Sol
