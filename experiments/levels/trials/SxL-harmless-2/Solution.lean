import spec.Model
import solution.Lemmas

namespace Company

open LeanBatfish.Ipsec

theorem same_level_tunnels (sites levels : Nat) (h : 3 ≤ sites) :
    SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro a ha
  simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range] at ha
  obtain ⟨s, ⟨s', hs', rfl⟩, l, ⟨l', hl', rfl⟩, rfl⟩ := ha
  -- the partner site: 1 for site 2, 2 for the others (never the pair {1, 3})
  let t := if s' + 1 = 2 then 1 else 2
  have ht1 : 1 ≤ t := by simp only [t]; split <;> omega
  have ht2 : t ≤ sites := by simp only [t]; split <;> omega
  have hst : s' + 1 ≠ t := by simp only [t]; split <;> omega
  refine ⟨{ gateway := innerName t (l' + 1), site := t, level := l' + 1 }, ?_, Ne.symm hst, rfl, ?_⟩
  · simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨t, ⟨t - 1, by omega, by omega⟩, l' + 1, ⟨l', hl', rfl⟩, rfl⟩
  · exact Sol.tunnelSetup (by omega) (by omega) (by omega) (by omega) ht1 ht2 hst
      (by simp only [t]; split <;> omega) (by simp only [t]; split <;> omega)

end Company
