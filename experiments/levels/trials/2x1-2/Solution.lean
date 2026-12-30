import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- A Boolean check for `TunnelSetup`. -/
def tunnelCheck (configs : Array LeanBatfish.Configuration) (g h : String) : Bool :=
  (topology configs).any fun e =>
    e.initiator.host == g && e.responder.host == h && e.session.protects &&
    (topology configs).any fun f =>
      f.initiator == e.responder && f.responder == e.initiator && f.session.protects

theorem tunnelCheck_sound (configs : Array LeanBatfish.Configuration) (g h : String)
    (hc : tunnelCheck configs g h = true) : TunnelSetup configs g h := by
  unfold tunnelCheck at hc
  rw [Array.any_eq_true'] at hc
  obtain ⟨e, he, hc⟩ := hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hc⟩ := hc
  rw [Array.any_eq_true'] at hc
  obtain ⟨f, hf, hc⟩ := hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨h4, h5⟩, h6⟩ := hc
  exact ⟨e, he, f, hf, h1, h2, h4, h5, h3, h6⟩

theorem tunnel_12 : tunnelCheck snapshot.configs "i1-1" "i2-1" = true := by native_decide
theorem tunnel_21 : tunnelCheck snapshot.configs "i2-1" "i1-1" = true := by native_decide

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks := by
  intro a ha
  simp only [innerNetworks, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨⟨"i2-1", 2, 1⟩, by simp [innerNetworks], by decide, rfl,
      tunnelCheck_sound _ _ _ tunnel_12⟩
  · exact ⟨⟨"i1-1", 1, 1⟩, by simp [innerNetworks], by decide, rfl,
      tunnelCheck_sound _ _ _ tunnel_21⟩

end Company
