import experiments.fattree.runs.trial.Facts

/-! Per-router facts, from the checks, for any network `N` that passes them. -/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model

variable {N : Network}

theorem all_at {f : Router → Bool} (h : N.routers.all f = true) (i : Fin N.size) :
    f N.routers[i] = true := by
  simp only [Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

theorem index_eq (h : c_index N = true) (i : Fin N.size) : N.routers[i].index = i.val := by
  simp only [c_index, List.all_eq_true, List.mem_range] at h
  have := h i.val i.isLt
  simp only [beq_iff_eq] at this
  rw [Array.getElem?_eq_getElem i.isLt] at this
  simpa using this

theorem states_index (h : c_index N = true) (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y N.routers[i].index = Y i := by
  rw [index_eq h]; simp [Network.states]

theorem misc_at (h : c_misc N = true) (i : Fin N.size) :
    N.routers[i].config.exportBgpFromBgpRib = true ∧ N.routers[i].config.keepsAdmin = true ∧
    N.routers[i].announcements = #[] ∧ N.routers[i].externalPeers = #[] ∧
    N.routers[i].ospfLinks = #[] ∧ N.routers[i].isisLinks = #[] ∧
    (∃ p, N.routers[i].bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false) ∧
    (∀ l ∈ N.routers[i].bgpLinks, 20 ≤ Bgp.adminCost l.session.localEnd.process
      (if l.session.isEbgp then .bgp else .ibgp)) := by
  have h := all_at h i
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
  revert h7
  split
  · rename_i p hp
    intro h7
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h7
    exact ⟨p, hp, h7.1, h7.2⟩
  · intro h; cases h

theorem simple_at (h : c_simple N = true) (i : Fin N.size) :
    N.routers[i].ospf = none ∧ N.routers[i].isis = none ∧ N.routers[i].conditionalStatics = #[] ∧
    N.routers[i].vrf.generatedRoutes = #[] ∧ N.routers[i].addPathSessions = #[] := by
  have h := all_at h i
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

end FatTree.Irregular.K20.Sol
