import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- A Boolean check of `TunnelSetup`. -/
def tunnelSetupB (configs : Array LeanBatfish.Configuration) (g h : String) : Bool :=
  (topology configs).any fun e => (topology configs).any fun f =>
    e.initiator.host == g && e.responder.host == h && f.initiator == e.responder &&
      f.responder == e.initiator && e.session.protects && f.session.protects

theorem tunnelSetupB_sound (configs : Array LeanBatfish.Configuration) (g h : String)
    (hb : tunnelSetupB configs g h = true) : TunnelSetup configs g h := by
  unfold tunnelSetupB at hb
  rw [Array.any_eq_true'] at hb
  obtain ⟨e, he, hb⟩ := hb
  rw [Array.any_eq_true'] at hb
  obtain ⟨f, hf, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hb
  exact ⟨e, he, f, hf, h1, h2, h3, h4, h5, h6⟩

/-- A Boolean check of `SameLevelTunnels`. -/
def sameLevelTunnelsB (configs : Array LeanBatfish.Configuration)
    (nets : List (InnerNetwork Nat Nat)) : Bool :=
  nets.all fun a => nets.any fun b =>
    b.site != a.site && b.level == a.level && tunnelSetupB configs a.gateway b.gateway

theorem sameLevelTunnelsB_sound (configs : Array LeanBatfish.Configuration)
    (nets : List (InnerNetwork Nat Nat)) (hb : sameLevelTunnelsB configs nets = true) :
    SameLevelTunnels configs nets := by
  intro a ha
  unfold sameLevelTunnelsB at hb
  rw [List.all_eq_true] at hb
  have := hb a ha
  rw [List.any_eq_true] at this
  obtain ⟨b, hb', hc⟩ := this
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
  exact ⟨b, hb', hc.1.1, hc.1.2, tunnelSetupB_sound _ _ _ hc.2⟩

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  sameLevelTunnelsB_sound _ _ (by native_decide)

end Company
