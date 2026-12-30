import spec.Model

namespace Company.Check

open LeanBatfish LeanBatfish.Ipsec

/-- A tunnel from `e`: an edge in `t` back from `e`'s responder to its initiator, both protected. -/
def backEdge (t : Array Edge) (e : Edge) : Bool :=
  t.any fun f => decide (f.initiator = e.responder) && decide (f.responder = e.initiator) &&
    f.session.protects

/-- A boolean check of `SameLevelTunnels`, searching the topology once per inner network. -/
def check {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level)) : Bool :=
  let t := topology configs
  nets.all fun a => t.any fun e =>
    decide (e.initiator.host = a.gateway) && e.session.protects &&
    nets.any (fun b => decide (b.gateway = e.responder.host) && decide (b.site ≠ a.site) &&
      decide (b.level = a.level)) &&
    backEdge t e

theorem check_sound {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level))
    (h : check configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [check, List.all_eq_true] at h
  have h := h a ha
  simp only [Array.any_eq_true', Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨e, he, ⟨⟨h1, h2⟩, ⟨b, hb, ⟨hb1, hb2⟩, hb3⟩⟩, h4⟩ := h
  simp only [backEdge, Array.any_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨f, hf, ⟨hf1, hf2⟩, hf3⟩ := h4
  exact ⟨b, hb, hb2, hb3, e, he, f, hf, h1, hb1.symm, hf1, hf2, h2, hf3⟩

end Company.Check
