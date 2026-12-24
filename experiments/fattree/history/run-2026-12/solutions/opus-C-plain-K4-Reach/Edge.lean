import experiments.fattree.runs.trial.Root

/-!
# The CB-edges: along a shortest path, a router selects a shortest path
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory Std.WP
open IndexedCBGraph

/-- Among the routes of a router's interface, those along a shortest path win (the solver). -/
theorem dominates (v : Nat) (hv : v ≠ 12) : Dominates (Intf v) (Sel v) := by
  have h1 : Intf v = fun r => Learned r (fun a => Short v a ∨ a.asPath.length > dist v) :=
    funext fun r => intf_ne hv
  have h2 : Sel v = fun r => Learned r (Short v) := funext fun r => sel_ne hv
  rw [h1, h2]
  dominates_vc [Learned, Short]

theorem router_of_get {n : Nat} {k : Router} (hk : network.routers[n]? = some k) :
    ∃ h : n < network.size, network.routers[(⟨n, h⟩ : Fin network.size)] = k := by
  rcases Nat.lt_or_ge n network.size with h | h
  · rw [Array.getElem?_eq_getElem h] at hk
    exact ⟨h, Option.some.inj hk⟩
  · simp [Array.getElem?_eq_none h] at hk

theorem bgp_some (i : Fin network.size) : ∃ p, network.routers[i].bgp = some p := by
  have h := of_allRouters chk_bgp i
  cases hp : network.routers[i].bgp with
  | none => rw [hp] at h; cases h
  | some p => exact ⟨p, rfl⟩

theorem learned_local {r : Route} {P : BgpAttrs → Prop} (h : Learned r P) :
    (r.bgp.getD {}).isTrackableLocal = false := by
  obtain ⟨_, _, _, a, ha, _, _, hom, _⟩ := h
  simp [ha, BgpAttrs.isTrackableLocal, hom]

section
variable (hvc : ∀ l ∈ table.links, table.Vc l)
include hvc

/-- **A CB-edge**: over a link `w → v` along a shortest path, once `w` selects a shortest path and
`v`'s neighbors' addresses resolve, `v` selects a shortest path. -/
theorem edge_true {v w : Fin network.size} (hv : v.val ≠ 12) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hlw : l.sender = w.val) (hd : dist v = dist w + 1)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ u, Inv u (Y u)) (hsrc : QB w (Y w)) (hown : Resolves v (Y v)) :
    QB v (network.system.update v Y x) := by
  obtain ⟨st, p, heq, hp, _, hbgp, hmain⟩ := update_shape v Y x hx
  rw [heq]
  obtain ⟨cands, hc, hsel⟩ := best_cands hp hbgp
  have hout := of_allRouters chk_outside v
  have hemp := of_allRouters chk_empty v
  have hbgpc := of_allRouters chk_bgp v
  have hlinks := of_allRouters chk_links v
  have hremote := of_allRouters chk_remote v
  simp only [Bool.and_eq_true] at hout
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hemp
  rw [hp] at hbgpc
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hbgpc
  simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq, Array.isEmpty_iff]
    at hlinks
  simp only [Array.all_eq_true', Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hremote
  have hYw : ∀ {l' : BgpLink}, l' ∈ network.routers[v].bgpLinks → l'.sender = w.val →
      network.states Y l'.sender = Y w := by
    intro l' _ h; rw [h]; exact states_eq Y w
  -- What `w` holds for the destination: its interface, and shortest paths if `w ≠ 12`.
  let Pk : Nat → Route → Prop := fun n r => Intf n r ∧ (n = w.val → w.val ≠ 12 → Sel n r)
  have hsrcAll : w.val ≠ 12 → (∀ r ∈ (Y w).bgpBest, r.network = FatTree.dst → Sel w r) ∧
      (∀ r ∈ (Y w).main, r.network = FatTree.dst → Sel w r) := by
    intro hw
    have h := hsrc
    unfold QB at h
    rw [if_neg hw] at h
    exact h.2
  let Cv : Route → Prop := fun z => Intf v z ∧ (From l.session.remoteIp z → Sel v z)
  have hfit : Every (FitsP blk Cv) cands := by
    refine bgpCandidates_fits (Pold := Intf v) (Pk := Pk) (M := fun _ _ => False)
      hc hout.2 (by simp [hbgpc.1]) ?_ ?_ ?_ ?_ ?_ (Every.ofKeepsP (hY v)).1 (by simp) ?_ ?_
    · intro name mech hnm pol hpol x hx hin y hy _
      rw [intf_ne hv] at hx
      rw [redistribute_bgp (learned_isBgp hx)] at hy; cases hy
    · intro ip s hs
      rw [hemp.1.1.2] at hs; simp at hs
    · intro l' hl' k _
      simpa using (hlinks l' hl').1.1.1.2
    · intro l' hl' k _
      rw [(hlinks l' hl').1.2]; simp
    · intro l' hl' k hk x hx hin
      by_cases hsw : l'.sender = w.val
      · by_cases hw12 : w.val = 12
        · refine send_fits hvc v hl' hk (fun z hz _ ho => ⟨hz, fun _ => ho ?_⟩) hx.1 hin
          rw [isOrigin_iff, hsw, hw12]
        · have hs := hx.2 hsw hw12
          obtain ⟨hlt, hkr⟩ := router_of_get hk
          have hkc : k.config = configAt snapshot l'.sender := by rw [← hkr]; exact cfg_eq _
          have hn := inBlock_iff.mp hin
          have hd' : dist v = dist l'.sender + 1 := by rw [hsw]; exact hd
          rw [cfg_eq v]
          refine sendFitsP_of_bgp hkc ?_ (triple_weaken (deliver_triple hvc v hl' hd' hn hx.1 hs)
            fun z hz => ⟨hz.1, fun _ => hz.2.1⟩)
          rw [hsw] at hs
          rw [sel_ne hw12] at hs
          exact learned_isBgp hs
      · refine send_fits hvc v hl' hk (fun z hz hfrom _ => ⟨hz, fun hfrom' => ?_⟩) hx.1 hin
        exfalso
        obtain ⟨a, ha, hra⟩ := hfrom
        obtain ⟨a', ha', hra'⟩ := hfrom'
        rw [ha] at ha'; cases ha'
        rw [hra] at hra'
        rcases hremote l hl l' hl' with h | h
        · exact hsw (hlw ▸ h)
        · exact h (ReceivedFrom.ip.inj hra')
    · intro l' hl' r hr hin
      refine ⟨(Every.ofKeepsP (neighbors_inv hY v hl')).1 r hr hin, fun hsw hw12 => ?_⟩
      rw [hYw hl' hsw] at hr
      rw [hsw]
      exact (hsrcAll hw12).2 r hr (inBlock_iff.mp hin)
    · intro l' hl' r hr hin
      refine ⟨(Every.ofKeepsP (neighbors_inv hY v hl')).2.2.1 r hr hin, fun hsw hw12 => ?_⟩
      rw [hYw hl' hsw] at hr
      rw [hsw]
      exact (hsrcAll hw12).1 r hr (inBlock_iff.mp hin)
  -- The route `w` selected, sent to `v`.
  obtain ⟨b, hb, hbn, hbs, hact⟩ : ∃ b ∈ (Y w).bgpBest, b.network = FatTree.dst ∧ Sel w b ∧
      (w.val ≠ 12 → (Rib.ofRoutes (Y w).main).isActive b = true) := by
    have h := hsrc
    unfold QB at h
    by_cases hw : w.val = 12
    · rw [if_pos hw] at h
      obtain ⟨b, hb, hbn, hown⟩ := h
      refine ⟨b, hb, hbn, ?_, fun h => absurd hw h⟩
      rw [hw, sel_12]; exact hown
    · rw [if_neg hw] at h
      obtain ⟨⟨b, hb, hbn, hact⟩, hall, _⟩ := h
      exact ⟨b, hb, hbn, hall b hb hbn, fun _ => hact⟩
  have hd' : dist v = dist l.sender + 1 := by rw [hlw]; exact hd
  have hbs' : Sel l.sender b := by rw [hlw]; exact hbs
  obtain ⟨e, he, z, hz, hzi, hzs, hznh, hzfrom⟩ :=
    through_of_triple (deliver_triple hvc v hl hd' hbn (sel_intf hbs') hbs')
  have hk : network.routers[l.sender]? = some network.routers[w] := by
    rw [hlw]; exact Array.getElem?_eq_getElem w.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨pw, hpw⟩ := bgp_some w
  have hap : l.session.reverse.additionalPaths = false := by
    simpa using (hlinks l hl).1.1.1.2
  rw [hYw hl hlw] at hxs
  have he' : Bgp.exportRoute network.routers[w].config l.session.reverse b = .ok (some e) := by
    rw [cfg_eq w, ← hlw]; exact he
  have hemem : e ∈ xs := by
    by_cases hw : w.val = 12
    · have hexp : network.routers[w].config.exportBgpFromBgpRib = true := by
        have := of_allRouters chk_empty w
        simp only [Bool.and_eq_true] at this
        exact this.1.2
      have hown' : OwnBgp b := by rw [hw, sel_12] at hbs; exact hbs
      obtain ⟨_, _, _, a, ha, _, _, hself, _⟩ := hown'
      exact exports_mem_self hxs hpw hap hexp hb (by simp [ha, hself]) he'
    · exact exports_mem hxs hpw hap hb (hact hw) he'
  have hz' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
    rw [cfg_eq v]; exact hz
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hown l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hYw hl hlw]; exact hxs)
    e hemem z hz' hres
  have hzn : z.network = FatTree.dst := by
    rw [(LeanBatfish.Reasoning.importRoute_network hz).1,
      (LeanBatfish.Reasoning.exportRoute_network he).1, hbn]
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  have hyfrom : From l.session.remoteIp y := by
    have := congrArg (fun k => k.2.1) hyk
    simp only [sourceKey] at this
    obtain ⟨a, ha, hra⟩ := hzfrom
    rw [ha] at this
    cases hyb : y.bgp with
    | none => rw [hyb] at this; cases this
    | some a' =>
      rw [hyb] at this
      simp only [Option.map_some, Option.some.injEq] at this
      exact ⟨a', hyb, this.trans hra⟩
  have hyS : Sel v y := (hfit y hy (inBlock_iff.mpr hyn)).2 hyfrom
  -- The selection: shortest paths dominate.
  have hall : ∀ r ∈ st.bgpBest, r.network = FatTree.dst → Sel v r := by
    rw [hsel]
    refine selectBgp_dominant_of (C := Intf v) (S := Sel v)
      (fun c hc hcn => (hfit c hc (inBlock_iff.mpr hcn)).1) (fun c hc => ?_)
      ⟨y, hy, hyn, hyS⟩ (dominates v hv)
    rw [intf_ne hv] at hc
    exact learned_local hc
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hsel] at hb'
  -- The main RIB: its routes for the destination are best paths.
  have hbase := of_allRouters chk_base v
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hbase
  have hoff : ∀ r ∈ network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting),
      r.network = FatTree.dst → r ∈ st.bgpBest := by
    intro r hr hrn
    rcases Array.mem_append.mp hr with hr | hr
    · exfalso
      have h := hbase.2 r hr
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h | ⟨⟨⟨h12, _⟩, _⟩, _⟩
      · simp [blk, hrn] at h
      · exact hv h12
    · exact (Array.mem_filter.mp hr).1
  have hb'S := hall b' hb' (hb'n.trans hyn)
  have hb'nr : b'.nonRouting = false := by
    rw [sel_ne hv] at hb'S; exact hb'S.2.2.1
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty
    (rs := network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b', Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hb'nr]⟩),
      hb'n.trans hyn, hb'nr⟩
  have hmb := hoff m (mem_mainRib hm) hmn
  unfold QB
  rw [if_neg hv]
  refine ⟨⟨m, hmb, hmn, ?_⟩, hall, fun r hr hrn => ?_⟩
  · rw [hmain]; exact isActive_mainRib hm
  · rw [hmain] at hr
    exact hall r (hoff r (mem_mainRib hr) hrn) hrn

end

end FatTree.Plain.K4.Sol
