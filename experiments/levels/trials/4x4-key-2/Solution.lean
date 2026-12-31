import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- No edge of the IPsec topology with initiator `i1-1` has a session that protects. -/
theorem i1_1_no_protect :
    (topology snapshot.configs).all
      (fun e => e.initiator.host != "i1-1" || !e.session.protects) = true := by
  native_decide

theorem no_tunnel_from_i1_1 (h : String) : ¬ TunnelSetup snapshot.configs "i1-1" h := by
  rintro ⟨e, he, _, _, hi, _, _, _, hp, _⟩
  have := Array.all_eq_true.mp i1_1_no_protect
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp he
  have := this k hk
  simp_all

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  obtain ⟨b, _, _, _, hb⟩ := h ⟨"i1-1", 1, 1⟩ (by simp [innerNetworks])
  exact no_tunnel_from_i1_1 _ hb

end Company
