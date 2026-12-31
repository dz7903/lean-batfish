import spec.Model
import spec.Labels
import solution.Check

namespace Company

open LeanBatfish.Ipsec

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  Sol.sameLevelB_sound _ _ (by native_decide)

end Company
