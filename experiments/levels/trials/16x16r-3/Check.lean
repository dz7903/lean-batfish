import spec.Model
import spec.Labels

/-! A Boolean checker for `SameLevelTunnels`, and its soundness. -/

namespace Company.Check

open LeanBatfish LeanBatfish.Ipsec

/-- Whether `g` and `h` have a tunnel set up, in the edges `es`. -/
def tunnel (es : Array Edge) (g h : String) : Bool :=
  es.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    es.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

def check {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level)) : Bool :=
  let es := topology configs
  nets.all fun a => nets.any fun b => b.site != a.site && b.level == a.level && tunnel es a.gateway b.gateway

theorem tunnel_sound {configs : Array Configuration} {g h : String}
    (hc : tunnel (topology configs) g h = true) : TunnelSetup configs g h := by
  simp only [tunnel, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨e, he, ⟨⟨⟨h1, h2⟩, h3⟩, f, hf, ⟨⟨h4, h5⟩, h6⟩⟩⟩ := hc
  exact ⟨e, he, f, hf, h1, h2, h4, h5, h3, h6⟩

theorem check_sound {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    {configs : Array Configuration} {nets : List (InnerNetwork Site Level)}
    (hc : check configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  simp only [check, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hc
  obtain ⟨b, hb, ⟨h1, h2⟩, h3⟩ := hc a ha
  exact ⟨b, hb, h1, h2, tunnel_sound h3⟩

end Company.Check
