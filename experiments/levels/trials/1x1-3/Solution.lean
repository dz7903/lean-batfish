import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  obtain ⟨b, hb, hs, _, _⟩ := h ⟨"i1-1", 1, 1⟩ (by simp [innerNetworks])
  simp [innerNetworks] at hb
  subst hb
  exact hs rfl

end Company
