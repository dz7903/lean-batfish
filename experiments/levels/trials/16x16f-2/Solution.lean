import solution.Check

namespace Company

open LeanBatfish.Ipsec

theorem same_level_tunnels :
    SameLevelTunnels (configs 16 16) (innerNetworks 16 16) :=
  Check.checkB_sound _ _ (by native_decide)

end Company
