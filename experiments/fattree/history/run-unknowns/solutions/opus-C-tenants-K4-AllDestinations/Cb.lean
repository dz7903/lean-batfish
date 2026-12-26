import experiments.fattree.runs.trial.Graph

/-!
# The CB-graph of one destination, and its conclusion

`Dest.cbGraph` assembles the `SystemCBGraph` from the conditions of `Graph.lean`; `main`
concludes with `SystemCBGraph.eventuallyStable` that every edge router eventually selects a BGP
route for the destination.
-/

namespace FatTree.Tenants.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

section
variable {D : Dest} (hN : netCheck = true) (hP : polCheck = true) (hB : bridgeCheck = true)
  (hC : D.check = true) (hF : Facts D)

theorem mem_edges {e : Edge network.size Bool} (he : e ∈ D.edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, ∃ hlt : l.sender < network.size,
      D.deliver l.sender v.val = true ∧
      e = { src := ⟨l.sender, hlt⟩, prem := true, dst := v, own := [false], concl := true } := by
  simp only [Dest.edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, he⟩ := he
  split at he
  · rename_i h
    cases he
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.1, h.2, rfl⟩
  · cases he

/-- **The CB-graph of destination `D`.** -/
def Dest.cbGraph : SystemCBGraph network.system (FatTree.Quiet network) Bool {} where
  Inv := Inv D
  Q := Qc D
  roots := D.roots
  edges := D.edges
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, hlt, -, rfl⟩ := mem_edges he
    intro h
    exact (rf hN v |>.links l hl).2.1 (congrArg Fin.val h)
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x hx hY => inv_update' hN hP hB hC hF v Y x hx hY
  root_update := by
    intro r hr Y x hx _ hown
    simp only [Dest.roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_update hN hP hB v Y x hx
    · exact root_origin' hN hP hB hC hF Y x hx (hown false (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨v, l, hl, hlt, hd, rfl⟩ := mem_edges he
    exact edge_update' hN hP hB hC hF v hl hlt hd Y x hx hY hsrc (hown false (by simp))

/-- The edge routers, each with its predicate `DstQ`. -/
def targets : List (Fin network.size × Bool) :=
  ((List.finRange network.size).filter fun v =>
    FatTree.tier (FatTree.hostOf network v) == some 0).map fun v => (v, true)

include hN hP hB hC hF in
/-- **Every edge router eventually selects a BGP route for the destination.** -/
theorem main : network.system.EventuallyStable (FatTree.Quiet network) network.init
    (FatTree.Reach.Requirement network D.d) := by
  obtain ⟨-, -, -, -, -, hconn⟩ := dcheck_parts hC
  refine (Dest.cbGraph hN hP hB hC hF).eventuallyStable (fun _ => keepsBlockP_empty) targets
    ?_ _ ?_
  · intro f hf
    simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      beq_iff_eq] at hf
    obtain ⟨v, hv, rfl⟩ := hf
    exact Connected.of_connected (hconn v hv)
  · intro Y _ hQ i hi
    have hmem : (i, true) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq]
      exact ⟨i, hi, rfl⟩
    obtain ⟨r, hr, hrn, -⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩

end

end FatTree.Tenants.K4.Sol
