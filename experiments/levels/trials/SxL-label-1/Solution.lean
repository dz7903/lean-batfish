import spec.Model

namespace Company

open LeanBatfish.Ipsec

theorem mem_numbers {n k : Nat} : k ∈ numbers n ↔ 1 ≤ k ∧ k ≤ n := by
  unfold numbers
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨k - 1, by omega, by omega⟩

theorem no_same_level_tunnels (sites levels : Nat) (h : 2 ≤ sites) (h' : 3 ≤ levels) :
    ¬ SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro hS
  have ha : ({ gateway := innerName 2 3, site := 2, level := levels + 1 } : InnerNetwork Nat Nat)
      ∈ innerNetworks sites levels := by
    unfold innerNetworks
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨2, mem_numbers.2 ⟨by omega, h⟩, 3, mem_numbers.2 ⟨by omega, h'⟩, by simp⟩
  obtain ⟨b, hb, hsite, hlevel, -⟩ := hS _ ha
  unfold innerNetworks at hb
  simp only [List.mem_flatMap, List.mem_map] at hb
  obtain ⟨s, -, l, hl, rfl⟩ := hb
  have hl' := (mem_numbers.1 hl).2
  simp only at hsite hlevel
  split at hlevel <;> omega

end Company
