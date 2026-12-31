import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

def tunnelB (configs : Array Configuration) (g h : String) : Bool :=
  let t := topology configs
  t.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    t.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

theorem tunnelB_sound (configs : Array Configuration) (g h : String)
    (hb : tunnelB configs g h = true) : TunnelSetup configs g h := by
  unfold tunnelB at hb
  simp only [Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨i, hi, ⟨⟨⟨h1, h2⟩, h3⟩, j, hj, ⟨⟨h4, h5⟩, h6⟩⟩⟩ := hb
  exact ⟨_, Array.getElem_mem hi, _, Array.getElem_mem hj, h1, h2, h4, h5, h3, h6⟩

def checkB (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  nets.all fun a => nets.any fun b => b.site != a.site && b.level == a.level &&
    tunnelB configs a.gateway b.gateway

theorem checkB_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (hb : checkB configs nets = true) : SameLevelTunnels configs nets := by
  unfold checkB at hb
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hb
  intro a ha
  obtain ⟨b, hb', ⟨⟨h1, h2⟩, h3⟩⟩ := hb a ha
  exact ⟨b, hb', h1, h2, tunnelB_sound _ _ _ h3⟩

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  checkB_sound _ _ (by native_decide)

end Company
