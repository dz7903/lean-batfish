import spec.Model
import spec.Labels

/-! The reference proof for the small networks: evaluate the property as it is stated. -/

open LeanBatfish.Ipsec

theorem Company.same_level_tunnels : SameLevelTunnels snapshot.configs innerNetworks := by
  unfold SameLevelTunnels TunnelSetup
  native_decide
