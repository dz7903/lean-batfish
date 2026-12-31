import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- No edge of the IPsec topology initiated by `i3-2` has an encrypting session. -/
theorem i32_no_protected :
    (topology snapshot.configs).all (fun e => !(e.initiator.host == "i3-2" && e.session.protects)) = true := by
  native_decide

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  obtain ⟨b, -, -, -, e, he, -, -, hi, -, -, -, hp, -⟩ :=
    h ⟨"i3-2", 3, 2⟩ (by simp [innerNetworks])
  have := Array.all_eq_true.mp i32_no_protected
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp he
  have := this k hk
  simp_all

end Company
