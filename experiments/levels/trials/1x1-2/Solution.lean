import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- The company has a single inner network, so no inner gateway has a same-level partner at
another site. -/
theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  obtain ⟨b, hb, hs, -⟩ := h ⟨"i1-1", 1, 1⟩ (by simp [innerNetworks])
  simp [innerNetworks] at hb
  subst hb
  exact hs rfl

end Company
