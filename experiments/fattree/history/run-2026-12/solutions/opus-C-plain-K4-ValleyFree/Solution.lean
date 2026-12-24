import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Graph

/-!
# V. Edge routers reach the destination along valley-free paths (4 pods, policy `plain`)

The proof is the CB-graph `Trial.graph` (`Graph.lean`): every router eventually selects a
shortest route to `edge0_0`'s subnet, whose path the interfaces describe by its rendering; at an
edge router such a path is valley-free (`Paths.lean`).
-/

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model

open Trial in
theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) := by
  refine graph.eventuallyStable (X := network.init) (fun v => inv_empty v)
    ((List.finRange network.size).map fun v => (v, 1)) ?_ _ ?_
  · intro f hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    exact LeanBatfish.Theory.IndexedCBGraph.Connected.of_connected (conn v)
  · intro Y _ hQ
    have hs : ∀ v, Qs v (Y v) := fun v =>
      hQ (v, 1) (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    refine ⟨fun i => ?_, fun i hi r hr => ?_⟩
    · obtain ⟨r, hr, hrn, _⟩ := (hs i).2.2
      exact ⟨r, hr, hrn⟩
    · have hS : S (role i.val) r := (hs i).2.1 r hr.1 (inBlock_iff.mpr hr.2)
      have h12 := edges i hi
      have hlt : i.val < 20 := size_eq ▸ i.isLt
      by_cases e12 : i.val = 12
      · rw [e12] at hS
        obtain ⟨a, hb, _, _, _, _, _, _, _, hren, _⟩ := hS
        exact valleyFree_of_render i hi r a hb (Or.inl hren)
      by_cases e13 : i.val = 13
      · rw [e13] at hS
        obtain ⟨a, hb, _, _, _, _, _, _, _, _, _, _, hre⟩ := hS
        exact valleyFree_of_render i hi r a hb
          (Or.inr (Or.inl (reC_strings _ (AsPath.plain_render _) hre)))
      · have h4 : role i.val = 4 := by
          unfold role
          simp only [e12, e13, ↓reduceIte]
          repeat' split
          all_goals omega
        rw [h4] at hS
        obtain ⟨a, hb, _, _, _, _, _, _, _, _, _, _, hre⟩ := hS
        exact valleyFree_of_render i hi r a hb
          (Or.inr (Or.inr (reEp_strings _ (AsPath.plain_render _) hre)))

end FatTree.Plain.K4
