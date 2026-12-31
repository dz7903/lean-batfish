import spec.Model
import spec.Labels

namespace Company

open LeanBatfish.Ipsec

/-- The edges of the topology whose session protects. -/
def protTopo : Array Edge := (topology snapshot.configs).filter (·.session.protects)

/-- A boolean check that inner network `a` has a tunnel to a same-level gateway at another site. -/
def okA (a : InnerNetwork Nat Nat) : Bool := protTopo.any fun e => e.initiator.host == a.gateway &&
  innerNetworks.any (fun b => b.gateway == e.responder.host && b.site != a.site && b.level == a.level) &&
  protTopo.any fun f => f.initiator == e.responder && f.responder == e.initiator

theorem okA_sound (a : InnerNetwork Nat Nat) (h : okA a = true) :
    ∃ b ∈ innerNetworks, b.site ≠ a.site ∧ b.level = a.level ∧
      TunnelSetup snapshot.configs a.gateway b.gateway := by
  unfold okA at h
  rw [Array.any_eq_true'] at h
  obtain ⟨e, he, h⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hg, hb⟩, hf⟩ := h
  rw [List.any_eq_true] at hb
  obtain ⟨b, hbm, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hb
  obtain ⟨⟨hbg, hs⟩, hl⟩ := hb
  rw [Array.any_eq_true'] at hf
  obtain ⟨f, hfm, hf⟩ := hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  unfold protTopo at he hfm
  rw [Array.mem_filter] at he hfm
  exact ⟨b, hbm, hs, hl, e, he.1, f, hfm.1, hg, hbg.symm, hf.1, hf.2, he.2, hfm.2⟩

theorem all_ok : innerNetworks.all okA = true := by native_decide

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks := by
  intro a ha
  exact okA_sound a (List.all_eq_true.mp all_ok a ha)

end Company
