import experiments.fattree.runs.trial.Graph

/-!
# The CB-root `true` at `edge0_0`: it selects its own route
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory Std.WP
open IndexedCBGraph

/-- `edge0_0`. -/
abbrev v12 : Fin network.size := ⟨12, fin12⟩

theorem redist_policy_some :
    ((configAt snapshot 12).routingPolicies.find? redistName).isSome = true := by native_decide

theorem neighbors_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    KeepsBlockP blk (Intf l.sender) (network.states Y l.sender) := by
  have hs := sender_lt v hl
  have := states_eq Y ⟨l.sender, hs⟩
  simp only at this
  rw [this]; exact hY _

section
variable (hvc : ∀ l ∈ table.links, table.Vc l)
include hvc

/-- The candidates of `edge0_0` for the destination are its own route. -/
theorem cands12_fit {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    {p : BgpProcess} (hp : network.routers[v12].bgp = some p) {cands : Array Route}
    (hc : network.routers[v12].bgpCandidates network.routers p (network.states Y) (Y v12)
        (Rib.ofRoutes (Y v12).main) #[] = .ok cands) :
    Every (FitsP blk OwnBgp) cands := by
  have hout := of_allRouters chk_outside v12
  have hemp := of_allRouters chk_empty v12
  have hbgpc := of_allRouters chk_bgp v12
  have hlinks := of_allRouters chk_links v12
  simp only [Bool.and_eq_true] at hout
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hemp
  rw [hp] at hbgpc
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hbgpc
  simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq, Array.isEmpty_iff] at hlinks
  have hp' : network.routers[12]!.bgp = some p := by rw [← getElem_12]; exact hp
  refine bgpCandidates_fits (Pold := Intf 12) (Pk := fun n r => Intf n r) (M := fun _ _ => False)
    hc hout.2 (by simp [hbgpc.1]) ?_ ?_ ?_ ?_ ?_ (Every.ofKeepsP (hY v12)).1 (by simp)
    (fun l hl => (Every.ofKeepsP (neighbors_inv hY v12 hl)).1)
    (fun l hl => (Every.ofKeepsP (neighbors_inv hY v12 hl)).2.2.1)
  · intro name mech hnm pol hpol x hx hin y hy _
    by_cases hxb : x.isBgpRoute = true
    · rw [redistribute_bgp hxb] at hy; cases hy
    rw [intf_12] at hx
    rcases hx with ⟨hb, hpr, hg⟩ | hown
    · rw [cfg_eq] at hnm hpol hy
      exact of_triple (origin_vc p hp' name mech hnm pol hpol x (inBlock_iff.mp hin) hb hpr hg)
        hy y rfl
    · exact absurd (ownBgp_isBgp hown) hxb
  · intro ip s hs
    rw [hemp.1.1.2] at hs; simp at hs
  · intro l hl k _
    simpa using (hlinks l hl).1.1.1.2
  · intro l hl k _
    rw [(hlinks l hl).1.2]; simp
  · intro l hl k hk x hx hin
    refine send_fits hvc v12 hl hk (fun z hz hfrom _ => ?_) hx hin
    change Intf 12 z at hz
    rw [intf_12] at hz
    rcases hz with ⟨hb, _⟩ | hown
    · obtain ⟨a, ha, _⟩ := hfrom; rw [hb] at ha; cases ha
    · exact hown

/-- **CB-root `true` at `edge0_0`**: with its connected route in its main RIB, it selects its
own route for the destination. -/
theorem root_true12 (Y : Fin network.size → RouterState) (x : Input) (hx : Quiet network v12 x)
    (hY : ∀ w, Inv w (Y w)) (hown : HasConn (Y v12)) : QB v12 (network.system.update v12 Y x) := by
  obtain ⟨st, p, heq, hp, _, hbgp, _⟩ := update_shape v12 Y x hx
  rw [heq]
  obtain ⟨cands, hc, hsel⟩ := best_cands hp hbgp
  have hfit := cands12_fit hvc hY hp hc
  have hp' : network.routers[12]!.bgp = some p := by rw [← getElem_12]; exact hp
  -- The connected route, and what its redistribution gives.
  obtain ⟨y, hy, hyn, hynr⟩ := hown
  have hyi := (Every.ofKeepsP (hY v12)).1 y hy (inBlock_iff.mpr hyn)
  change Intf 12 y at hyi
  rw [intf_12] at hyi
  obtain ⟨hb, hpr, hg⟩ : y.bgp = none ∧ y.protocol = .connected ∧ y.generated = false := by
    rcases hyi with h | ⟨_, _, hnr, _⟩
    · exact h
    · rw [hnr] at hynr; cases hynr
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp redist_policy_some
  obtain ⟨o, ho, z, rfl, _⟩ := of_triple_ok (origin_strong hp' hpol y hyn hb hpr hg)
  have hzn : z.network = FatTree.dst := (LeanBatfish.Reasoning.redistribute_network ho).trans hyn
  -- It is among the originated routes, so some candidate is for the destination.
  have hexp : network.routers[v12].config.exportBgpFromBgpRib = true := by
    have := of_allRouters chk_empty v12
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  have hcand : ∃ c ∈ cands, c.network = FatTree.dst := by
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horig, h⟩ := bind_ok hc
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [hexp, ↓reduceIte] at horig
    have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)] := by simp
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    simp only [proc12_redist hp', Option.bind_some, cfg_eq] at hzs
    rw [hpol] at hzs
    have hz : z ∈ originated := collect_mem horig hmem (zs := zs) (by
      simp only [proc12_redist hp', Option.bind_some, cfg_eq]; rw [hpol]; exact hzs)
      (collect_mem hzs (x := y) (zs := #[z]) (Array.mem_toList_iff.mpr hy)
        (by simp [ho, bind, Except.bind, pure, Except.pure]) (by simp))
    obtain ⟨w, hw, hwn⟩ := localBest_network p hz
    obtain ⟨c, hcm, hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
      (Array.mem_append_left _ (Array.mem_append_left _ hw))
    refine ⟨c, hcm, ?_⟩
    have := congrArg Prod.fst hck
    simp only [sourceKey] at this
    rw [this, hwn, hzn]
  obtain ⟨c, hcm, hcn⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v12).main) (old := (Y v12).bgp) hcm
  rw [← hsel] at hb
  have hbc : b ∈ cands := by rw [hsel] at hb; exact mem_selectBgp (Or.inr hb)
  show if v12.val = 12 then _ else _
  rw [if_pos rfl]
  exact ⟨b, hb, hbn.trans hcn, hfit b hbc (inBlock_iff.mpr (hbn.trans hcn))⟩

end

end FatTree.Plain.K4.Sol
