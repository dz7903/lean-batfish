import spec.Model
import spec.Labels

/-! The reference proof for concrete networks with a fault: the check of `Once.lean` is also complete,
so if it says no, the property does not hold. -/

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- For every inner network there is another one of its level with edges both ways that encrypt. -/
def check (es : Array Edge) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  let good := es.filter (·.session.protects)
  nets.all fun a => nets.any fun b => b.site != a.site && b.level == a.level &&
    good.any fun e => e.initiator.host == a.gateway && e.responder.host == b.gateway &&
      good.any fun f => f.initiator == e.responder && f.responder == e.initiator

theorem check_complete {configs : Array Configuration} {nets : List (InnerNetwork Nat Nat)}
    (h : SameLevelTunnels configs nets) : check (topology configs) nets = true := by
  simp only [check, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    Array.any_eq_true', Array.mem_filter]
  intro a ha
  obtain ⟨b, hb, hs, hl, e, he, f, hf, h1, h2, h3, h4, hep, hfp⟩ := h a ha
  exact ⟨b, hb, ⟨hs, hl⟩, e, ⟨he, hep⟩, ⟨h1, h2⟩, f, ⟨hf, hfp⟩, h3, h4⟩

theorem check_fails : check (topology snapshot.configs) innerNetworks = false := by native_decide

theorem no_same_level_tunnels : ¬ SameLevelTunnels snapshot.configs innerNetworks := fun h =>
  absurd (check_complete h) (by simp [check_fails])

end Company
