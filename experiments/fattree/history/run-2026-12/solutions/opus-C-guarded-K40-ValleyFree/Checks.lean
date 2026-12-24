import experiments.fattree.runs.trial.Native

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] FatTree.Guarded.K40.network FatTree.Guarded.K40.snapshot

theorem checks : c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ c5 = true := by
  have h := allChecks_true
  unfold allChecks at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem size_eq : network.size = 2000 := by
  have h := checks.1
  rw [c1.eq_1] at h
  exact of_decide_eq_true h

theorem index_eq (v : Fin network.size) : network.routers[v].index = v.val := by
  have h := checks.2.1
  rw [c2.eq_1] at h
  rw [List.all_eq_true] at h
  have h := h v.val (List.mem_range.mpr v.isLt)
  rw [Bool.and_eq_true] at h
  have h1 := of_decide_eq_true h.1
  rwa [getElem!_pos network.routers v.val v.isLt] at h1

theorem role_e00 (i : Nat) (hi : i < network.size) : roleAt i = .e00 ↔ i = 1200 := by
  have h := checks.2.1
  rw [c2.eq_1] at h
  rw [List.all_eq_true] at h
  have h := h i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

theorem routerOk (v : Fin network.size) : routerOkB network.routers[v] = true := by
  have h := checks.2.2.1
  rw [c3.eq_1] at h
  rw [Array.all_eq_true] at h
  exact h v.val v.isLt

theorem stepOk : network.stepCheck = true := checks.2.2.2.1

theorem config_e00 (h1200 : 1200 < network.size) :
    network.routers[1200].config = snapshot.configs[1200]! := by
  have h := checks.2.2.2.2
  rw [c5.eq_1] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha, hb⟩, hu⟩, hs⟩ := h
  have ha := of_decide_eq_true ha
  have hb := of_decide_eq_true hb
  have hs := of_decide_eq_true hs
  have hn : network = Network.ofSnapshot snapshot := by unfold network; rfl
  have key : ∀ N, N = Network.ofSnapshot snapshot → ∀ i (h : i < N.size),
      N.routers[i].config ∈ snapshot.configs := by
    intro N hN i h; subst hN; exact config_mem_of_ofSnapshot snapshot (m := fun _ => true) ⟨i, h⟩
  have hmem : network.routers[1200].config ∈ snapshot.configs := key network hn 1200 h1200
  rw [getElem!_pos snapshot.configs 1200 hs]
  rw [getElem!_pos network.routers 1200 h1200] at ha
  rw [getElem!_pos snapshot.configs 1200 hs] at hb
  exact config_eq_of_hostname snapshot hmem hs (by rw [hb]; exact hu) (by rw [ha, hb])

end FatTree.Guarded.K40.Sol
