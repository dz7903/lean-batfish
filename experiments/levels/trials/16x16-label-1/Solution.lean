import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

set_option maxRecDepth 100000 in
/-- `i2-3` is the only inner network at level 17, so it has no same-level partner at
another site. -/
theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  obtain ⟨b, hb, hs, hl, -⟩ := h ⟨"i2-3", 2, 17⟩ (by decide)
  have key : ∀ b ∈ innerNetworks, b.level = 17 → b.site = 2 := by decide
  exact hs (key b hb hl)

end Company
