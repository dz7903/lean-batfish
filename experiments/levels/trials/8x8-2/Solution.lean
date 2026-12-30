import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- A Boolean check of `TunnelSetup` over a precomputed topology. -/
def tunnelB (t : Array Edge) (g h : String) : Bool :=
  t.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    t.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

theorem tunnelB_sound (configs : Array Configuration) (g h : String)
    (hb : tunnelB (topology configs) g h = true) : TunnelSetup configs g h := by
  unfold tunnelB at hb
  rw [Array.any_eq_true] at hb
  obtain ⟨i, hi, he⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
  rw [Array.any_eq_true] at h4
  obtain ⟨j, hj, hf⟩ := h4
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨h5, h6⟩, h7⟩ := hf
  exact ⟨_, Array.getElem_mem hi, _, Array.getElem_mem hj, h1, h2, h5, h6, h3, h7⟩

/-- A Boolean check of `SameLevelTunnels`. -/
def checkB (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  let t := topology configs
  nets.all fun a => nets.any fun b =>
    b.site != a.site && b.level == a.level && tunnelB t a.gateway b.gateway

theorem checkB_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (hb : checkB configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  unfold checkB at hb
  rw [List.all_eq_true] at hb
  have := hb a ha
  rw [List.any_eq_true] at this
  obtain ⟨b, hb', hc⟩ := this
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact ⟨b, hb', h1, h2, tunnelB_sound _ _ _ h3⟩

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  checkB_sound _ _ (by native_decide)

end Company
