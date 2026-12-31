import solution.Sound

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem mem_numbers {x n : Nat} : x ∈ numbers n ↔ 1 ≤ x ∧ x ≤ n := by
  unfold numbers
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

theorem allOk_eq : allOk = true := by native_decide

theorem witness {s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    ∃ b ∈ innerNetworks, b.site ≠ s ∧ b.level = l ∧ TunnelSetup configs (innerName s l) b.gateway := by
  have h := allOk_eq
  unfold allOk at h
  simp only [List.all_eq_true, List.any_eq_true] at h
  obtain ⟨k, -, hk⟩ := h s hs l hl
  unfold witnessOk at hk
  split at hk
  · rename_i t m _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨hts, hml⟩, ht⟩, hk⟩ := hk
    split at hk
    · rename_i c d hc hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hk
      obtain ⟨⟨hcn, hdn⟩, j', -, he⟩ := hk
      have hT := tunnelSetup_of_edgeOk (Array.mem_of_getElem? hc) (Array.mem_of_getElem? hd) he
      rw [hcn, hdn] at hT
      refine ⟨{ gateway := innerName t m, site := t, level := m }, ?_, hts, hml, hT⟩
      unfold innerNetworks
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨t, mem_numbers.2 ht, m, hml ▸ hl, rfl⟩
    · simp at hk
  · simp at hk

theorem same_level_tunnels :
    SameLevelTunnels configs innerNetworks := by
  intro a ha
  unfold innerNetworks at ha
  simp only [List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  exact witness hs hl

end Company
