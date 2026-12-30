import spec.Model
import spec.Labels

namespace Company.Sol

open LeanBatfish LeanBatfish.Ipsec

def checkNet {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (edges : Array Edge) (nets : List (InnerNetwork Site Level)) (a : InnerNetwork Site Level) : Bool :=
  edges.any fun e => e.initiator.host == a.gateway && e.session.protects &&
    edges.any (fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects) &&
    nets.any fun b => !(b.site == a.site) && b.level == a.level && b.gateway == e.responder.host

def check {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level)) : Bool :=
  let edges := topology configs
  nets.all (checkNet edges nets)

theorem check_sound {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level))
    (h : check configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [check, List.all_eq_true] at h
  have := h a ha
  simp only [checkNet, Array.any_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at this
  obtain ⟨i, hi, ⟨⟨he1, he2⟩, ⟨j, hj, ⟨⟨hf1, hf2⟩, hf3⟩⟩⟩, ⟨b, hb, ⟨hb1, hb2⟩, hb3⟩⟩ := this
  refine ⟨b, hb, hb1, hb2, ?_⟩
  refine ⟨_, Array.getElem_mem hi, _, Array.getElem_mem hj, he1, hb3.symm, hf1, hf2, he2, hf3⟩

end Company.Sol
