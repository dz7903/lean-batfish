import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

instance (configs : Array LeanBatfish.Configuration) (g h : String) :
    Decidable (TunnelSetup configs g h) := by
  unfold TunnelSetup; infer_instance

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks := by
  unfold SameLevelTunnels
  native_decide

end Company
