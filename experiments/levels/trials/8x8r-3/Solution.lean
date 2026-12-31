import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- A Boolean check of `TunnelSetup` over a precomputed topology. -/
def tunnelB (topo : Array Edge) (g h : String) : Bool :=
  topo.any fun e => e.initiator.host == g && e.responder.host == h &&
    e.session.protects && topo.any fun f =>
      f.initiator == e.responder && f.responder == e.initiator && f.session.protects

def checkB (topo : Array Edge) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  nets.all fun a => nets.any fun b =>
    b.site != a.site && b.level == a.level && tunnelB topo a.gateway b.gateway

theorem tunnelB_sound (configs : Array Configuration) (g h : String)
    (hb : tunnelB (topology configs) g h = true) : TunnelSetup configs g h := by
  simp only [tunnelB, Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨i, hi, ⟨⟨⟨h1, h2⟩, h3⟩, j, hj, ⟨h4, h5⟩, h6⟩⟩ := hb
  exact ⟨_, Array.getElem_mem hi, _, Array.getElem_mem hj, h1, h2, h4, h5, h3, h6⟩

theorem checkB_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (hc : checkB (topology configs) nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [checkB, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq] at hc
  obtain ⟨b, hb, ⟨h1, h2⟩, h3⟩ := hc a ha
  exact ⟨b, hb, h1, h2, tunnelB_sound configs _ _ h3⟩

theorem checkB_true : checkB (topology snapshot.configs) innerNetworks = true := by
  native_decide

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  checkB_sound _ _ checkB_true

end Company
