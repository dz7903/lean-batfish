import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- There is only one inner network, so no inner gateway of another site to tunnel with. -/
theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  obtain ⟨b, hb, hsite, -, -⟩ := h ⟨"i1-1", 1, 1⟩ (by simp [innerNetworks])
  simp [innerNetworks] at hb
  subst hb
  exact hsite rfl

end Company
