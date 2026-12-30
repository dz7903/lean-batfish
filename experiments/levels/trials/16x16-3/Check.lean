import spec.Model
import spec.Labels

namespace Company.Check

open LeanBatfish LeanBatfish.Ipsec

/-- A decidable form of `SameLevelTunnels`, scanning only the edges whose sessions protect. -/
def check (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  let prot := (topology configs).filter (·.session.protects)
  nets.all fun a => prot.any fun e =>
    e.initiator.host == a.gateway &&
    nets.any (fun b => b.gateway == e.responder.host && b.site != a.site && b.level == a.level) &&
    prot.any (fun f => f.initiator == e.responder && f.responder == e.initiator)

theorem check_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (h : check configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [check, List.all_eq_true] at h
  have h := h a ha
  rw [Array.any_eq_true'] at h
  obtain ⟨e, he, h⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Array.any_eq_true', bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨h1, ⟨b, hb, ⟨⟨h2, h3⟩, h4⟩⟩⟩, ⟨f, hf, h5, h6⟩⟩ := h
  rw [Array.mem_filter] at he hf
  exact ⟨b, hb, h3, h4, e, he.1, f, hf.1, h1, h2.symm, h5, h6, he.2, hf.2⟩

end Company.Check
