import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Proof

/-!
# V. Every router reaches the destination along a valley-free path (4 pods, policy `irregular`)

The property follows from the CB-graph `FatTree.Irregular.K4.Sol.graph` (`Proof.lean`): every
router's predicate `sel` is connected, so eventually every router selects a route of `G`; and the
invariant keeps every route a router selects for the destination among `U1`, whose routes are
all valley-free.
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) := by
  refine Sol.graph.eventuallyStable (fun _ => ⟨keepsBlock_empty, keepsBlock_empty⟩) Sol.targets
    Sol.targets_connected _ ?_
  intro Y hY hQ i
  have hsel : Sol.Q i .sel (Y i) := hQ (i, .sel) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  obtain ⟨r, hr, hrn, _⟩ := hsel
  refine ⟨⟨r, hr, hrn⟩, fun r' ⟨hr', hr'n⟩ => ?_⟩
  have hU : r' ∈ Sol.U1 i.val :=
    (Every.ofKeeps (hY i).1).2.2.1 r' hr' (by show Sol.blk r'.network = true; simp [Sol.blk, hr'n])
  have hv := Sol.valleyAll
  simp only [Sol.valleyAllB, List.all_eq_true, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne,
    ne_eq] at hv
  rcases hv i (List.mem_finRange i) r' hU with h | h
  · exact absurd hr'n h
  · split at h
    · rename_i l hl
      exact ⟨l, hl, upThenDown_of h⟩
    · cases h

end FatTree.Irregular.K4
