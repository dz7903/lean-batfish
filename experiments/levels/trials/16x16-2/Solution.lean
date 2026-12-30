import spec.Model
import spec.Labels
import solution.Check

namespace Company

open LeanBatfish.Ipsec

theorem check_true : Sol.check snapshot.configs innerNetworks = true := by
  native_decide

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  Sol.check_sound _ _ check_true

end Company
