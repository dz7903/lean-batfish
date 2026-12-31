import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- A Boolean check of `TunnelSetup` over a computed topology. -/
def tunnelB (t : Array Edge) (g h : String) : Bool :=
  t.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    t.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

theorem tunnelB_sound (configs : Array Configuration) (g h : String)
    (hb : tunnelB (topology configs) g h = true) : TunnelSetup configs g h := by
  unfold tunnelB at hb
  rw [Array.any_eq_true'] at hb
  obtain ⟨e, he, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq, Array.any_eq_true'] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, f, hf, ⟨h4, h5⟩, h6⟩ := hb
  exact ⟨e, he, f, hf, h1, h2, h4, h5, h3, h6⟩

def sameLevelB (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  let t := topology configs
  nets.all fun a => nets.any fun b =>
    b.site != a.site && b.level == a.level && tunnelB t a.gateway b.gateway

theorem sameLevelB_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (hb : sameLevelB configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  unfold sameLevelB at hb
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hb
  obtain ⟨b, hb', ⟨h1, h2⟩, h3⟩ := hb a ha
  exact ⟨b, hb', h1, h2, tunnelB_sound _ _ _ h3⟩

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  sameLevelB_sound _ _ (by native_decide)

end Company
