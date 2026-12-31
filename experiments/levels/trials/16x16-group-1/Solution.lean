import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- No edge of the IPsec topology initiated by `i3-2` negotiates a session that encrypts
(its IKE policy uses Diffie–Hellman group 5, the other gateways' group 14). -/
theorem i3_2_no_protected_session :
    (topology snapshot.configs).all
      (fun e => !(e.initiator.host == "i3-2" && e.session.protects)) = true := by
  native_decide

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  obtain ⟨b, -, -, -, e, he, f, -, hi, -, -, -, hp, -⟩ :=
    h ⟨"i3-2", 3, 2⟩ (by decide)
  have := Array.all_eq_true_iff_forall_mem.mp i3_2_no_protected_session e he
  simp [hi, hp] at this

end Company
