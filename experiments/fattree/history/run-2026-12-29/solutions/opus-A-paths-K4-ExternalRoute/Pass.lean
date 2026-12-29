import experiments.fattree.runs.trial.Open
import experiments.fattree.runs.trial.Policies

/-! # P3: open links pass every route of the class -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

def linkB (t : Nat) (i : Fin network.size) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | some k =>
    !useOutputAttributesFor k.config && !useOutputAttributesFor network.routers[i].config &&
    l.session.reverse.isEbgp && l.session.isEbgp &&
    l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    fabricAses.contains l.session.reverse.localAs &&
    decide (4200000000 ≤ l.session.localAs) && l.session.localAs != l.session.reverse.localAs &&
    (if h : l.sender < network.size then !(upAses ⟨l.sender, h⟩).contains l.session.localAs
      else false) &&
    exportPolB k.config t (k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy) &&
    importB network.routers[i].config t
      (l.session.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find?)
  | none => false

theorem class_prepend' {t : Nat} {r e : Route} {a : Nat} (ha : a ∈ fabricAses) {F asns : List Nat}
    (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns) (hr : r.asPath = pathOf F asns)
    (he : e.asPath = pathOf (a :: F) asns) (hc : OfClass t r) : OfClass t e := by
  intro u h1 h8
  unfold InClass
  rw [he, class_prepend u ha hF hw, ← hr]
  exact hc u h1 h8

theorem passes_of_link {p : Prefix} {t : Nat} (i : Fin network.size) {l : BgpLink}
    (hc : linkB t i l = true) : Passes p t i l := by
  intro hs k hk r hU hrp
  unfold linkB at hc
  rw [hk] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, bne_iff_ne,
    ne_eq, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfk, hfi⟩, hre⟩, hle⟩, hmode⟩, hfab⟩, hlas⟩, hne⟩, hup⟩, hexp⟩, himp⟩ := hc
  simp only [hs, dite_true, Bool.not_eq_true'] at hup
  obtain ⟨⟨_, hcls⟩, ⟨F, asns, hpath, hF, hw⟩, hbgp, _, hnoexp, hnoadv, _⟩ := hU
  have hFf : ∀ b ∈ F, b ∈ fabricAses := fun b hb => upAses_fabric _ b (hF b hb)
  obtain ⟨attrs, hb⟩ : ∃ attrs, r.bgp = some attrs := by
    unfold Route.isBgpRoute at hbgp
    simp only [Bool.and_eq_true] at hbgp
    exact Option.isSome_iff_exists.mp hbgp.1
  have hcomm : communitiesOf r = attrs.communities := by simp [communitiesOf, hb]
  obtain ⟨pre, hpre, hpnh, hpas, _, _, _, _⟩ := preExport_some (s := l.session.reverse) hb
    (hcomm ▸ hnoadv) (hcomm ▸ hnoexp) hre hmode
  obtain ⟨wn, cn, xn, cn', xn', rm, sets, hpol, hcp, hxp, hd, hout⟩ := exportPol_sound hexp
  have hrun := run_of_outcome (gvT_sound hcls hFf hw hpath) hout
  have hex := export_eq hfk hpol hcp hxp hrun hd hpre
  simp only [Option.isSome_some, ite_true] at hex
  obtain ⟨e, he_def⟩ : ∃ e, e = Bgp.postExport l.session.reverse r.nextHopIp? (outRoute r pre (some sets)) :=
    ⟨_, rfl⟩
  rw [← he_def] at hex
  have hfr := outR_frame r sets pre
  have hnh0 : (outRoute r pre (some sets)).nextHopIp? = none := by
    simp only [outRoute, Route.nextHopIp?, hfr.1, hpnh]
  obtain ⟨henh, heas, hebgp, _, _, _⟩ := postExport_facts l.session.reverse r.nextHopIp? _ hnh0 hre
  rw [← he_def] at henh heas hebgp
  have hepath : e.asPath = pathOf (l.session.reverse.localAs :: F) asns := by
    rw [heas]; simp only [outRoute]; rw [hfr.2.2.1, hpas, hpath]; exact pathOf_cons _ _ _
  have hecls : OfClass t e := class_prepend' hfab hFf hw hpath hepath hcls
  obtain ⟨n, rm', sets', hpol', hd', hout'⟩ := importB_sound himp
  have hrun' := run_of_outcome (gvT_sound hecls (fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hfab
    · exact hFf b hb) hw hepath) hout'
  obtain ⟨attrse, hbe⟩ := Option.isSome_iff_exists.mp hebgp
  have hloop : Bgp.AsPath.containsAs attrse.asPath l.session.localAs = false := by
    have : attrse.asPath = e.asPath := by simp [Route.asPath, hbe]
    rw [this, hepath, pathOf, containsAs_single]
    simp only [List.cons_append, List.contains_cons, List.contains_append, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq]
    refine ⟨fun h => hne h, ?_, by omega, ?_⟩
    · cases hc : F.contains l.session.localAs
      · rfl
      · have h2 := hF _ (List.contains_iff_mem.mp hc)
        rw [← List.contains_iff_mem] at h2
        rw [h2] at hup; cases hup
    · simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
      intro x hx hxe
      have := (hw x hx).2
      rw [← hxe] at this
      exact absurd hlas (Nat.not_le.mpr this)
  have henh' : e.nextHopIp? = some l.session.reverse.localIp := by
    simp only [Route.nextHopIp?, henh]
  have himp' := import_eq hfi hbe hloop henh' hpol' hrun' hd'
  refine ⟨e, _, hex, himp', ?_⟩
  simp only [Option.isSome_some, ite_true, outRoute]
  rw [(outR_frame _ _ _).1]
  rfl


def openB (t : Nat) (i : Fin network.size) : Bool :=
  (if i.val < 8 then network.routers[i].bgpLinks.any fun l =>
      decide (8 ≤ l.sender ∧ l.sender < 12) && linkB t i l else true) &&
  (if 12 ≤ i.val then network.routers[i].bgpLinks.any fun l =>
      decide (l.sender < 8) && linkB t i l else true)

theorem openCheck : (List.range 8).all (fun t0 =>
    (List.finRange network.size).all fun i => openB (t0 + 1) i) = true := by native_decide

theorem open_of (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size) : openB t i = true := by
  have h := openCheck
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, true_implies] at h
  have := h (t - 1) (by omega) i
  rwa [show t - 1 + 1 = t by omega] at this

theorem size_eq : network.size = 20 := by native_decide

theorem aggr_open (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size) (hi : isAggr i) :
    ∃ l ∈ network.routers[i].bgpLinks, ∃ hs : l.sender < network.size,
      isCore ⟨l.sender, hs⟩ ∧ Passes p t i l := by
  have h := open_of t h1 h8 i
  simp only [openB, Bool.and_eq_true] at h
  have h := h.1
  simp only [isAggr] at hi
  simp only [hi, ite_true, Array.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, ⟨hs1, hs2⟩, hl⟩ := h
  have hs : network.routers[i].bgpLinks[j].sender < network.size := by
    have := size_eq; omega
  exact ⟨_, Array.getElem_mem hj, hs, ⟨hs1, hs2⟩, passes_of_link i hl⟩

theorem edge_open (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size) (hi : isEdge i) :
    ∃ l ∈ network.routers[i].bgpLinks, ∃ hs : l.sender < network.size,
      isAggr ⟨l.sender, hs⟩ ∧ Passes p t i l := by
  have h := open_of t h1 h8 i
  simp only [openB, Bool.and_eq_true] at h
  have h := h.2
  simp only [isEdge] at hi
  simp only [hi, ite_true, Array.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, hs1, hl⟩ := h
  have hs : network.routers[i].bgpLinks[j].sender < network.size := by
    have := size_eq; omega
  exact ⟨_, Array.getElem_mem hj, hs, hs1, passes_of_link i hl⟩

end FatTree.Paths.K4.Trial
