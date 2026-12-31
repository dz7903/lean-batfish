import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

set_option maxRecDepth 100000 in
/-- Level 17 is used only at site 2 (by `i2-3`). -/
theorem level17_only_site2 :
    ∀ b ∈ innerNetworks, b.level = 17 → b.site = 2 := by
  decide

/-- `i2-3` is the only inner network at level 17, so it has no inner gateway of its level at
another site to have a tunnel with. -/
theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  obtain ⟨b, hb, hs, hl, _⟩ := h ⟨"i2-3", 2, 17⟩ (by decide)
  exact hs (level17_only_site2 b hb hl)

end Company
