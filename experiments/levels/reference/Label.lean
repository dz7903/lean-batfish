import solution.Edges

/-! The reference proof for the fault `label`: no other network has the level of `i2-3`. -/

namespace Company.Reference

open LeanBatfish Ipsec

theorem no_same_level_tunnels (S L : Nat) (h : 2 ≤ S) (h' : 3 ≤ L) :
    ¬ SameLevelTunnels (configs S L) (innerNetworks S L) := by
  intro H
  obtain ⟨b, hb, hs, hl, _⟩ := H ⟨innerName 2 3, 2, L + 1⟩ (by
    simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨2, mem_numbers.mpr (by omega), 3, mem_numbers.mpr (by omega), by simp⟩)
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨t, _, l, hl', rfl⟩ := hb
  have := mem_numbers.mp hl'
  simp only at hs hl
  split at hl <;> omega

end Company.Reference
