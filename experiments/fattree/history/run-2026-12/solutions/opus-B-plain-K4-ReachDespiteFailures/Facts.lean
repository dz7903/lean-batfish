import experiments.fattree.runs.trial.Checks

/-!
# The computed checks, as statements about each router
-/

namespace FatTree.Plain.K4.CB

open LeanBatfish LeanBatfish.Model

theorem size_eq : network.size = 20 := by native_decide

theorem lt20 (v : Fin network.size) : v.val < 20 := size_eq ▸ v.isLt

theorem getElem?_fin (v : Fin network.size) : network.routers[v.val]? = some network.routers[v] :=
  Array.getElem?_eq_getElem v.isLt

theorem shape (v : Fin network.size) :
    network.routers[v].index = v.val ∧ network.routers[v].ospfLinks = #[] ∧
    network.routers[v].isisLinks = #[] ∧ network.routers[v].announcements = #[] ∧
    network.routers[v].config.exportBgpFromBgpRib = true ∧
    (∃ p, network.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      (Bgp.ribSettings p).localOriginationTieBreaker = .noPreference ∧ p.aggregates = #[]) ∧
    (∀ l ∈ network.routers[v].bgpLinks, l.sender < 20 ∧ l.sender ≠ v.val ∧
      l.session.reverse.additionalPaths = false ∧
      resolvesB network.routers[v] l.session.remoteIp = true) ∧
    (∀ l ∈ network.routers[v].bgpLinks, ∀ l' ∈ network.routers[v].bgpLinks,
      l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender) ∧
    network.blockRouterCheck blk U menu network.routers[v] = true := by
  have h := List.all_eq_true.mp shape_ok v.val (List.mem_range.mpr (lt20 v))
  simp only [shapeB, getElem?_fin] at h
  revert h
  generalize network.routers[v] = r
  intro h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Array.all_eq_true',
    bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidx, ho⟩, hi⟩, ha⟩, hexp⟩, hbgp⟩, hl⟩, hinj⟩, hblock⟩ := h
  refine ⟨hidx, ho, hi, ha, hexp, ?_, fun l hl' => ?_, fun l hl1 l' hl2 he => ?_, hblock⟩
  · split at hbgp
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Array.isEmpty_iff] at hbgp
      exact ⟨p, hp, hbgp.1.1, hbgp.1.2, hbgp.2⟩
    · cases hbgp
  · have := hl l hl'
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · rcases hinj l hl1 l' hl2 with h | h
    · exact absurd he h
    · exact h

theorem dom (v : Fin network.size) : domB v.val = true :=
  List.all_eq_true.mp dom_ok v.val (List.mem_range.mpr (lt20 v))

theorem links (v : Fin network.size) : linksB v.val = true :=
  List.all_eq_true.mp links_ok v.val (List.mem_range.mpr (lt20 v))

theorem transit (v : Fin network.size) (hv : v.val ≠ origin) : transitB v.val = true :=
  List.all_eq_true.mp transit_ok v.val
    (List.mem_filter.mpr ⟨List.mem_range.mpr (lt20 v), by simpa using hv⟩)

end FatTree.Plain.K4.CB
