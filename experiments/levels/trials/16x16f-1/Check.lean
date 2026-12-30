import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- A boolean check for `SameLevelTunnels`, computing the topology once. -/
def check (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  let t := (topology configs).filter (·.session.protects)
  nets.all fun a => t.any fun e =>
    decide (e.initiator.host = a.gateway) &&
    nets.any (fun b => decide (b.gateway = e.responder.host) && decide (b.site ≠ a.site) &&
      decide (b.level = a.level)) &&
    t.any fun f => decide (f.initiator = e.responder) && decide (f.responder = e.initiator)

theorem check_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (h : check configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [check, List.all_eq_true, Array.any_eq_true', List.any_eq_true, Array.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, ⟨he, hpe⟩, ⟨hea, b, hb, ⟨hbg, hbs⟩, hbl⟩, f, ⟨hf, hpf⟩, hfi, hfr⟩ := h a ha
  exact ⟨b, hb, hbs, hbl, e, he, f, hf, hea, hbg.symm, hfi, hfr, hpe, hpf⟩

end Company
