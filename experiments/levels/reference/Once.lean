import spec.Model
import spec.Labels

/-! The reference proof for the largest network: a check that computes the topology once, proved
to imply the property, and evaluated. -/

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- The edges that encrypt between hosts of a list of pairs. -/
def check (es : Array Edge) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  let good := es.filter (·.session.protects)
  nets.all fun a => nets.any fun b => b.site != a.site && b.level == a.level &&
    good.any fun e => e.initiator.host == a.gateway && e.responder.host == b.gateway &&
      good.any fun f => f.initiator == e.responder && f.responder == e.initiator

theorem check_sound {configs : Array Configuration} {nets : List (InnerNetwork Nat Nat)}
    (h : check (topology configs) nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [check, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    Array.any_eq_true', Array.mem_filter] at h
  obtain ⟨b, hb, ⟨hs, hl⟩, e, ⟨he, hep⟩, ⟨h1, h2⟩, f, ⟨hf, hfp⟩, h3, h4⟩ := h a ha
  exact ⟨b, hb, hs, hl, e, he, f, hf, h1, h2, h3, h4, hep, hfp⟩

theorem same_level_tunnels : SameLevelTunnels snapshot.configs innerNetworks :=
  check_sound (by native_decide)

end Company
