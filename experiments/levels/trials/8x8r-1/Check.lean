import LeanBatfish.Semantics.SecurityLevels

/-! A Boolean check of `SameLevelTunnels`, and its soundness. -/

namespace LeanBatfish.Ipsec

/-- The pairs `(g, h)` of hosts with a tunnel set up, from `g`'s side. -/
def tunnelPairs (configs : Array Configuration) : Array (String × String) :=
  let p := (topology configs).filter (·.session.protects)
  p.filterMap fun e =>
    if p.any (fun f => f.initiator == e.responder && f.responder == e.initiator) then
      some (e.initiator.host, e.responder.host)
    else none

theorem tunnelPairs_sound {configs : Array Configuration} {g h : String}
    (hm : (g, h) ∈ tunnelPairs configs) : TunnelSetup configs g h := by
  unfold tunnelPairs at hm
  simp only [Array.mem_filterMap] at hm
  obtain ⟨e, he, hx⟩ := hm
  rw [Array.mem_filter] at he
  split at hx
  · rename_i hany
    rw [Array.any_eq_true'] at hany
    obtain ⟨f, hf, hff⟩ := hany
    rw [Array.mem_filter] at hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hff
    exact ⟨e, he.1, f, hf.1, hx.1, hx.2, hff.1, hff.2, he.2, hf.2⟩
  · cases hx

def checkSameLevel {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    (configs : Array Configuration) (nets : List (InnerNetwork Site Level)) : Bool :=
  let t := tunnelPairs configs
  nets.all fun a => nets.any fun b =>
    decide (b.site ≠ a.site) && decide (b.level = a.level) && t.contains (a.gateway, b.gateway)

theorem checkSameLevel_sound {Site Level : Type} [DecidableEq Site] [DecidableEq Level]
    {configs : Array Configuration} {nets : List (InnerNetwork Site Level)}
    (hc : checkSameLevel configs nets = true) : SameLevelTunnels configs nets := by
  intro a ha
  unfold checkSameLevel at hc
  rw [List.all_eq_true] at hc
  have := hc a ha
  rw [List.any_eq_true] at this
  obtain ⟨b, hb, hbb⟩ := this
  simp only [Bool.and_eq_true, decide_eq_true_eq, Array.contains_iff_mem] at hbb
  exact ⟨b, hb, hbb.1.1, hbb.1.2, tunnelPairs_sound hbb.2⟩

end LeanBatfish.Ipsec
