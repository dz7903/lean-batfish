import spec.Model

namespace Company

open LeanBatfish.Ipsec

theorem no_same_level_tunnels :
    ¬ (∀ sites levels : Nat, 2 ≤ sites →
      SameLevelTunnels (configs sites levels) (innerNetworks sites levels)) := by
  intro h
  have h3 := h 3 2 (by decide)
  unfold SameLevelTunnels TunnelSetup at h3
  revert h3
  native_decide

end Company
