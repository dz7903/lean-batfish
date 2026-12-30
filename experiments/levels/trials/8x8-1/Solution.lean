import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- Boolean version of `TunnelSetup` over a precomputed topology. -/
def tunnelB (topo : Array Edge) (g h : String) : Bool :=
  topo.any fun e => e.initiator.host == g && e.responder.host == h &&
    e.session.protects && topo.any fun f =>
      f.initiator == e.responder && f.responder == e.initiator && f.session.protects

theorem tunnelB_sound (configs : Array Configuration) (g h : String)
    (H : tunnelB (topology configs) g h = true) : TunnelSetup configs g h := by
  unfold tunnelB at H
  rw [Array.any_eq_true'] at H
  obtain ⟨e, he, H⟩ := H
  simp only [Bool.and_eq_true, beq_iff_eq] at H
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, H⟩ := H
  rw [Array.any_eq_true'] at H
  obtain ⟨f, hf, H⟩ := H
  simp only [Bool.and_eq_true, beq_iff_eq] at H
  obtain ⟨⟨h4, h5⟩, h6⟩ := H
  exact ⟨e, he, f, hf, h1, h2, h4, h5, h3, h6⟩

def checkB (topo : Array Edge) : Bool :=
  innerNetworks.all fun a => innerNetworks.any fun b =>
    b.site != a.site && b.level == a.level && tunnelB topo a.gateway b.gateway

theorem checkB_true : checkB (topology snapshot.configs) = true := by native_decide

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks := by
  intro a ha
  have H := checkB_true
  unfold checkB at H
  rw [List.all_eq_true] at H
  obtain ⟨b, hb, H⟩ := List.any_eq_true.mp (H a ha)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  exact ⟨b, hb, h1, h2, tunnelB_sound _ _ _ h3⟩

end Company
