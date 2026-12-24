import experiments.fattree.runs.trial.Graph

/-!
# The checks on the network's structure, decided, and what they say
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 1000000

theorem structChk_ok : structChk = true := by native_decide

theorem chainsChk_ok : chainsChk = true := by native_decide

theorem size_eq : network.size = 180 := by
  have h := structChk_ok
  simp only [structChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem stepCheck_ok : network.stepCheck = true := by
  have h := structChk_ok
  simp only [structChk, Bool.and_eq_true] at h
  exact h.2

theorem e00Chk_ok : e00Chk = true := by
  have h := structChk_ok
  simp only [structChk, Bool.and_eq_true] at h
  exact h.1.2

theorem routerChk_ok (v : Fin network.size) : routerChk v.val = true := by
  have h := structChk_ok
  simp only [structChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1.1.2 v.val v.isLt

/-- What the checks say about router `v`. -/
structure Facts (v : Fin network.size) : Prop where
  index : (rt v).index = v.val
  hostname : (rt v).config.hostname = (configAt snapshot v.val).hostname
  unique : uniqueHost snapshot (configAt snapshot v.val).hostname = true
  inSnap : v.val < snapshot.configs.size
  role_e00 : (role v.val = .e00) ↔ v.val = e00Idx
  ospf : (rt v).ospf = none
  isis : (rt v).isis = none
  ospfLinks : (rt v).ospfLinks = #[]
  isisLinks : (rt v).isisLinks = #[]
  statics : (rt v).conditionalStatics.all (outsideB blk ·.network) = true
  generated : (rt v).vrf.generatedRoutes.all (outsideB blk ·.network) = true
  ospfLocal : (rt v).ospfLocal.all (outsideB blk ·.network) = true
  isisLocal1 : (rt v).isisLocal1.all (outsideB blk ·.network) = true
  isisLocal2 : (rt v).isisLocal2.all (outsideB blk ·.network) = true
  base : if v.val = e00Idx then
      (rt v).base.all (fun y => !blk y.network ||
        (y.bgp.isNone && y.protocol == .connected && !y.generated)) = true ∧
      (rt v).base.any (fun y => y.network == dstP && !y.nonRouting) = true
    else (rt v).base.all (outsideB blk ·.network) = true
  announcements : (rt v).announcements.all (outsideB blk ·.network) = true
  bgp : ∃ p, (rt v).bgp = some p ∧ p.aggregates.all (outsideB blk ·.network) = true ∧
    (Bgp.ribSettings p).multipath = false
  external : (rt v).externalPeers = #[]
  fwd : fwdRouterB (rt v) = true
  exportRib : (rt v).config.exportBgpFromBgpRib = true
  links : ∀ l ∈ (rt v).bgpLinks, l.sender < network.size ∧ l.sender ≠ v.val ∧
    (match network.routers[l.sender]? with
      | some _ => !l.session.reverse.additionalPaths &&
          l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network)
      | none => false) = true ∧
    (rt v).base.any (fun y => y.network == Prefix.make l.session.remoteIp 31 &&
      !y.nonRouting) = true

theorem facts (v : Fin network.size) : Facts v := by
  have h := routerChk_ok v
  have hg : (network.routers[v.val]!) = rt v := getElem!_pos _ _ _
  simp only [routerChk, hg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, h16, ?_, h18, h19,
    h20, ?_⟩
  · constructor
    · intro hh; simpa [hh] using h5.symm
    · intro hh; simpa [hh] using h5
  · split
    · rename_i hv; simpa [hv, Bool.and_eq_true] using h15
    · rename_i hv; simpa [hv] using h15
  · revert h17
    cases (rt v).bgp with
    | none => intro h; simp at h
    | some p => intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨p, rfl, h⟩
  · intro l hl
    have := Array.all_eq_true'.mp h21 l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

end FatTree.Guarded.K12.Trial
