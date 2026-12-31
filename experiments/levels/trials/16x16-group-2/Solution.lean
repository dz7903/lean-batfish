import spec.Model
import spec.Labels

/-! The inner gateway `i3-2` uses Diffie–Hellman group 5 in its IKE policy, while every other
gateway uses group 14, so no session it initiates is established: it has no tunnel set up. -/

namespace Company

open LeanBatfish.Ipsec

/-- No session that `i3-2` initiates protects. -/
theorem i3_2_no_protected_session :
    (topology snapshot.configs).all
      (fun e => e.initiator.host != "i3-2" || !e.session.protects) = true := by
  native_decide

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels snapshot.configs innerNetworks := by
  intro h
  have ha : (⟨"i3-2", 3, 2⟩ : InnerNetwork Nat Nat) ∈ innerNetworks :=
    List.elem_iff.mp (by native_decide)
  obtain ⟨b, _, _, _, e, he, f, _, h1, _, _, _, h5, _⟩ := h _ ha
  have := Array.all_eq_true'.mp i3_2_no_protected_session e he
  simp_all

end Company
