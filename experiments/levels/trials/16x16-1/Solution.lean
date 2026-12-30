import spec.Model
import spec.Labels

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- The edges whose session protects. -/
def protectedEdges (configs : Array Configuration) : Array Edge :=
  (topology configs).filter fun e => e.session.protects

/-- A Boolean check of `SameLevelTunnels`. -/
def checkTunnels {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level)) : Bool :=
  let P := protectedEdges configs
  nets.all fun a => P.any fun e => e.initiator.host == a.gateway &&
    nets.any (fun b => b.gateway == e.responder.host && b.site != a.site && b.level == a.level) &&
    P.any (fun f => f.initiator == e.responder && f.responder == e.initiator)

theorem checkTunnels_sound {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level))
    (h : checkTunnels configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [checkTunnels, List.all_eq_true] at h
  have h := h a ha
  simp only [Array.any_eq_true', List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq, protectedEdges, Array.mem_filter] at h
  obtain ⟨e, ⟨he, hpe⟩, ⟨⟨hg, b, hb, ⟨hbg, hbs⟩, hbl⟩, f, ⟨hf, hpf⟩, hfi, hfr⟩⟩ := h
  exact ⟨b, hb, hbs, hbl, e, he, f, hf, hg, hbg.symm, hfi, hfr, hpe, hpf⟩

theorem same_level_tunnels :
    SameLevelTunnels snapshot.configs innerNetworks :=
  checkTunnels_sound _ _ (by native_decide)

end Company
