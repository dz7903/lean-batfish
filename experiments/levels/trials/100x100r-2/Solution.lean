import spec.Model
import solution.Sound

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem netChk_sound {a : InnerNetwork Nat Nat} (H : netChk a = true) :
    ∃ b ∈ innerNetworks, b.site ≠ a.site ∧ b.level = a.level ∧
      TunnelSetup configs a.gateway b.gateway := by
  unfold netChk at H
  obtain ⟨⟨⟨t, m⟩, k1⟩, _, H⟩ := List.any_eq_true.mp H
  simp only at H
  split at H <;> try contradiction
  split at H <;> try contradiction
  rename_i b hb
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at H
  obtain ⟨⟨hs, hl⟩, ht⟩ := H
  exact ⟨b, List.mem_of_getElem? hb, hs, hl, tunnelChk_sound ht⟩

theorem all_netChk : innerNetworks.all netChk = true := by native_decide

theorem same_level_tunnels :
    SameLevelTunnels configs innerNetworks := by
  intro a ha
  exact netChk_sound (List.all_eq_true.mp all_netChk a ha)

end Company
