import spec.Model

namespace Company.Check

open LeanBatfish LeanBatfish.Ipsec

/-- The reverse half of a tunnel: an edge from `e`'s responder back to its initiator. -/
def reverseB (topo : Array Edge) (e : Edge) : Bool :=
  topo.any fun f => f.initiator == e.responder && f.responder == e.initiator && f.session.protects

def tunnelB (topo : Array Edge) (g h : String) : Bool :=
  topo.any fun e => e.initiator.host == g && e.responder.host == h && e.session.protects &&
    reverseB topo e

def checkB (topo : Array Edge) (nets : List (InnerNetwork Nat Nat)) : Bool :=
  nets.all fun a => nets.any fun b =>
    b.site != a.site && b.level == a.level && tunnelB topo a.gateway b.gateway

theorem tunnelB_sound (configs : Array Configuration) (g h : String)
    (hb : tunnelB (topology configs) g h = true) : TunnelSetup configs g h := by
  unfold tunnelB reverseB at hb
  rw [Array.any_eq_true'] at hb
  obtain ⟨e, he, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq, Array.any_eq_true'] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, f, hf, ⟨h4, h5⟩, h6⟩ := hb
  exact ⟨e, he, f, hf, h1, h2, h4, h5, h3, h6⟩

theorem checkB_sound (configs : Array Configuration) (nets : List (InnerNetwork Nat Nat))
    (hb : checkB (topology configs) nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  unfold checkB at hb
  rw [List.all_eq_true] at hb
  have := hb a ha
  rw [List.any_eq_true] at this
  obtain ⟨b, hb', hc⟩ := this
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  exact ⟨b, hb', hc.1.1, hc.1.2, tunnelB_sound _ _ _ hc.2⟩

end Company.Check
