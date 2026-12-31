import spec.Model

namespace Company

open LeanBatfish.Ipsec

theorem no_same_level_tunnels (sites levels : Nat) (h : 2 ≤ sites) (h' : 3 ≤ levels) :
    ¬ SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro hs
  have ha : ({ gateway := innerName 2 3, site := 2, level := levels + 1 } : InnerNetwork Nat Nat)
      ∈ innerNetworks sites levels := by
    simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨2, ⟨1, by omega, rfl⟩, 3, ⟨2, by omega, rfl⟩, by simp⟩
  obtain ⟨b, hb, hsite, hlevel, -⟩ := hs _ ha
  simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range] at hb
  obtain ⟨s, ⟨i, hi, rfl⟩, l, ⟨j, hj, rfl⟩, rfl⟩ := hb
  simp only at hsite hlevel
  split at hlevel <;> omega

end Company
