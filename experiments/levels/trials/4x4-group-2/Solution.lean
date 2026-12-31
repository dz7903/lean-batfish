import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- No edge of the IPsec topology initiated by `i3-2` has a protecting session. -/
theorem i32_no_protecting_edge :
    (topology snapshot.configs).any
      (fun e => e.initiator.host == "i3-2" && e.session.protects) = false := by
  native_decide

theorem no_tunnel_from_i32 (h : String) : ¬ TunnelSetup snapshot.configs "i3-2" h := by
  rintro ⟨e, he, f, _, hi, _, _, _, hp, _⟩
  have : (topology snapshot.configs).any
      (fun e => e.initiator.host == "i3-2" && e.session.protects) = true :=
    Array.any_eq_true'.mpr ⟨e, he, by simp [hi, hp]⟩
  rw [i32_no_protecting_edge] at this
  exact Bool.false_ne_true this

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro hs
  obtain ⟨b, _, _, _, ht⟩ := hs ⟨"i3-2", 3, 2⟩ (by simp [innerNetworks])
  exact no_tunnel_from_i32 _ ht

end Company
