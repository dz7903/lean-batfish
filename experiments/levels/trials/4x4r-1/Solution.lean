import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- A Boolean version of `TunnelSetup`. -/
def tunnelSetupB (configs : Array Configuration) (g h : String) : Bool :=
  let t := topology configs
  t.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    t.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

theorem tunnelSetupB_sound (configs : Array Configuration) (g h : String)
    (hb : tunnelSetupB configs g h = true) : TunnelSetup configs g h := by
  simp only [tunnelSetupB, Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨i, hi, ⟨⟨⟨h1, h2⟩, h3⟩, j, hj, ⟨⟨h4, h5⟩, h6⟩⟩⟩ := hb
  exact ⟨_, Array.getElem_mem hi, _, Array.getElem_mem hj, h1, h2, h4, h5, h3, h6⟩

/-- A Boolean version of `SameLevelTunnels`. -/
def sameLevelTunnelsB {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level)) : Bool :=
  nets.all fun a => nets.any fun b =>
    decide (b.site ≠ a.site) && decide (b.level = a.level) && tunnelSetupB configs a.gateway b.gateway

theorem sameLevelTunnelsB_sound {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level))
    (hb : sameLevelTunnelsB configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [sameLevelTunnelsB, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hb
  obtain ⟨b, hb', ⟨h1, h2⟩, h3⟩ := hb a ha
  exact ⟨b, hb', h1, h2, tunnelSetupB_sound _ _ _ h3⟩

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  sameLevelTunnelsB_sound _ _ (by native_decide)

end Company
