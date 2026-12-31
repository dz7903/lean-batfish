import spec.Model
import spec.Labels

namespace Company.Sol

open LeanBatfish LeanBatfish.Ipsec

/-- Boolean version of `TunnelSetup` over a precomputed topology. -/
def tunnelB (t : Array Edge) (g h : String) : Bool :=
  t.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    t.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

theorem tunnelB_sound (configs : Array Configuration) (g h : String)
    (hb : tunnelB (topology configs) g h = true) : TunnelSetup configs g h := by
  unfold tunnelB at hb
  rw [Array.any_eq_true'] at hb
  obtain ⟨e, he, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hb⟩ := hb
  rw [Array.any_eq_true'] at hb
  obtain ⟨f, hf, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨h4, h5⟩, h6⟩ := hb
  exact ⟨e, he, f, hf, h1, h2, h4, h5, h3, h6⟩

/-- Boolean version of `SameLevelTunnels`. -/
def sameLevelB (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  let t := topology configs
  nets.all fun a => nets.any fun b => b.site != a.site && b.level == a.level &&
    tunnelB t a.gateway b.gateway

theorem sameLevelB_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (hb : sameLevelB configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  unfold sameLevelB at hb
  rw [List.all_eq_true] at hb
  have := hb a ha
  rw [List.any_eq_true] at this
  obtain ⟨b, hbm, hb⟩ := this
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
  exact ⟨b, hbm, hb.1.1, hb.1.2, tunnelB_sound _ _ _ hb.2⟩

end Company.Sol
