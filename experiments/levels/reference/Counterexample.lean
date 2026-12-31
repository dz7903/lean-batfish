import spec.Model

/-! The reference proof that the property does not hold for every size: 3 sites and 2 levels. -/

namespace Company

open LeanBatfish.Ipsec

theorem no_same_level_tunnels :
    ¬ (∀ sites levels : Nat, 2 ≤ sites →
      SameLevelTunnels (configs sites levels) (innerNetworks sites levels)) := fun h =>
  absurd (h 3 2 (by decide)) (by unfold SameLevelTunnels TunnelSetup; native_decide)

end Company
