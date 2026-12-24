import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph

/-!
# V. Every router reaches the destination along a valley-free path (20 pods, policy `irregular`)

The proof is the converges-before graph `Proof.graph` (`Graph.lean`): its invariant keeps the
routes for the destination within symbolic interfaces (`Iface.lean`), every link condition
proved by the SMT solver (`Links*.lean`); its converged predicates say that each router selects a
route of its interface. Eventual stability comes from `SystemCBGraph.eventuallyStable`, and a
route of an interface is valley-free (`Final.lean`). See `NOTES.md`.
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) := by
  refine Proof.graph.eventuallyStable (X := network.init) (fun _ => Model.keepsBlockP_empty)
    ((List.finRange network.size).map fun v => (v, Proof.Ix.sel)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact Proof.connected_sel v
  · intro Y hY hQ i
    have hsel : Proof.Sel i (Y i) := hQ (i, .sel) (by simp)
    obtain ⟨r, hr, hrn, -, -⟩ := hsel
    refine ⟨⟨r, hr, hrn⟩, fun r' ⟨hr', hrn'⟩ => ?_⟩
    have hfits := (Model.Every.ofKeepsP (hY i)).2.2.1 r' hr'
      (by simp [Model.InBlock, Proof.blk, hrn'])
    exact Proof.vf_of_iface i r' hfits

end FatTree.Irregular.K20
