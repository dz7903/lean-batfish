import spec.Model
import spec.Labels

/-! The reference proof for one site: there is no other site. -/

open LeanBatfish.Ipsec

theorem Company.no_same_level_tunnels : ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  simp [SameLevelTunnels, innerNetworks]
