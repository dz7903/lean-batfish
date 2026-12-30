import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks := by
  unfold SameLevelTunnels TunnelSetup
  native_decide

end Company
