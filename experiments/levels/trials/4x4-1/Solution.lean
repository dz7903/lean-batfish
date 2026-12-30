import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- A Boolean check of `TunnelSetup` over a list of edges. -/
def tunnelCheck (es : List Edge) (g h : String) : Bool :=
  es.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    es.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

/-- A Boolean check of `SameLevelTunnels`. -/
def levelsCheck (es : List Edge) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  nets.all fun a => nets.any fun b => b.site != a.site && b.level == a.level &&
    tunnelCheck es a.gateway b.gateway

theorem tunnelCheck_sound (configs : Array Configuration) (g h : String)
    (hc : tunnelCheck (topology configs).toList g h = true) : TunnelSetup configs g h := by
  simp only [tunnelCheck, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨e, he, ⟨⟨h1, h2⟩, h3⟩, f, hf, ⟨h4, h5⟩, h6⟩ := hc
  exact ⟨e, Array.mem_def.mpr he, f, Array.mem_def.mpr hf, h1, h2, h4, h5, h3, h6⟩

theorem levelsCheck_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (hc : levelsCheck (topology configs).toList nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [levelsCheck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    ne_eq, beq_iff_eq] at hc
  obtain ⟨b, hb, ⟨h1, h2⟩, h3⟩ := hc a ha
  exact ⟨b, hb, h1, h2, tunnelCheck_sound configs _ _ h3⟩

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  levelsCheck_sound _ _ (by native_decide)

end Company
