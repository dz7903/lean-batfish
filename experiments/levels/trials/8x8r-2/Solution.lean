import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- A Boolean version of `TunnelSetup`, over a precomputed topology. -/
def tunnelB (t : Array Edge) (g h : String) : Bool :=
  t.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    t.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

theorem tunnelB_sound (configs : Array LeanBatfish.Configuration) (g h : String)
    (hb : tunnelB (topology configs) g h = true) : TunnelSetup configs g h := by
  unfold tunnelB at hb
  rw [Array.any_eq_true'] at hb
  obtain ⟨e, he, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hf⟩ := hb
  rw [Array.any_eq_true'] at hf
  obtain ⟨f, hf, hb⟩ := hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨h4, h5⟩, h6⟩ := hb
  exact ⟨e, he, f, hf, h1, h2, h4, h5, h3, h6⟩

/-- A Boolean version of `SameLevelTunnels`. -/
def checkB (t : Array Edge) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  nets.all fun a => nets.any fun b => b.site != a.site && b.level == a.level &&
    tunnelB t a.gateway b.gateway

theorem checkB_sound (configs : Array LeanBatfish.Configuration) (nets : List (InnerNetwork Nat Nat))
    (hb : checkB (topology configs) nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  unfold checkB at hb
  rw [List.all_eq_true] at hb
  have := hb a ha
  rw [List.any_eq_true] at this
  obtain ⟨b, hb', hc⟩ := this
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact ⟨b, hb', h1, h2, tunnelB_sound configs _ _ h3⟩

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  checkB_sound _ _ (by native_decide)

end Company
