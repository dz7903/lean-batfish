import experiments.fattree.runs.trial.Inv

/-!
# The checks, unpacked
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem rok (v : Fin network.size) : routerOk v = true :=
  List.all_eq_true.mp routers_ok v (List.mem_finRange v)

structure RF (v : Fin network.size) : Prop where
  index : network.routers[v].index = v.val
  fwd : fwdRouterB network.routers[v] = true
  ospf : network.routers[v].ospf = none
  isis : network.routers[v].isis = none
  statics : network.routers[v].conditionalStatics = #[]
  gens : network.routers[v].vrf.generatedRoutes = #[]
  ann : network.routers[v].announcements = #[]
  fromRib : network.routers[v].config.exportBgpFromBgpRib = true
  out : useOutputAttributesFor network.routers[v].config = false
  bgp : ∃ bp, network.routers[v].bgp = some bp ∧ bp.aggregates = #[]
  base : ∀ b ∈ network.routers[v].base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true
  extCore : network.routers[v].externalPeers.isEmpty = false → tierOf v = some 2
  ext : ∀ e ∈ network.routers[v].externalPeers, e.2.isEbgp = true ∧ 4200000000 ≤ e.2.localAs ∧
    covered network.routers[v] e.1 = true
  links : ∀ l ∈ network.routers[v].bgpLinks, linkStruct v l = true
  safe : ∀ l ∈ network.routers[v].bgpLinks, linkSafe v l = true
  wan : wanSafe v = true

theorem rf (v : Fin network.size) : RF v := by
  have h := rok v
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h12, ?_, fun e he => ⟨(h14 e he).1.1, (h14 e he).1.2, (h14 e he).2⟩, h15, h16, h17⟩
  · revert h11; split
    · rename_i bp hbp; intro h; exact ⟨bp, hbp, by simpa using h⟩
    · simp
  · intro he; rcases h13 with h | h
    · exfalso; rw [h] at he; simp at he
    · exact h

theorem step_checkK : network.stepCheckK = true := by native_decide

end FatTree.Exits.K4
