import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- A Boolean check of `TunnelSetup` over a precomputed topology. -/
def tunnelCheck (t : Array Edge) (g h : String) : Bool :=
  t.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    t.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

/-- A Boolean check of `SameLevelTunnels`. -/
def sameLevelCheck (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  let t := topology configs
  nets.all fun a => nets.any fun b =>
    b.site != a.site && b.level == a.level && tunnelCheck t a.gateway b.gateway

theorem tunnelCheck_sound (configs : Array Configuration) (g h : String)
    (hc : tunnelCheck (topology configs) g h = true) : TunnelSetup configs g h := by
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

theorem sameLevelCheck_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (hc : sameLevelCheck configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  unfold sameLevelCheck at hc
  rw [List.all_eq_true] at hc
  have hc := hc a ha
  rw [List.any_eq_true] at hc
  obtain ⟨b, hb, hc⟩ := hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact ⟨b, hb, h1, h2, tunnelCheck_sound configs _ _ h3⟩

end Company
