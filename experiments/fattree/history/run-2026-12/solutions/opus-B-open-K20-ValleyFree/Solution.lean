import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Proof

/-!
# V. Every router reaches the destination along a valley-free path, whatever comes from outside (20 pods, policy `open`)

The CB-graph of `FatTree.Trial.cbGraph` (`Proof.lean`) for this network, with the menus
`FatTree.Trial.U` (`Data.lean`); its conditions are checked by evaluation.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

/-- All the checks of the CB-graph, on this network, in one evaluation (the menus are computed
once). -/
theorem checks :
    (FatTree.Trial.globalB network FatTree.Trial.U && FatTree.Trial.vfAllB network FatTree.Trial.U &&
      FatTree.Trial.edgesB network FatTree.Trial.U && FatTree.Trial.rootsB network &&
      FatTree.Trial.connB network) = true := by
  native_decide

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) := by
  have h := checks
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg, hv⟩, he⟩, hr⟩, hc⟩ := h
  exact FatTree.Trial.valley_free_of_checks hg hv he hr hc

end FatTree.Open.K20
