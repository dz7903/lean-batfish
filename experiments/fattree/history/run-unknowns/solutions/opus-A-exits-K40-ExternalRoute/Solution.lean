import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.CheckK40Step
import experiments.fattree.runs.trial.CheckK40C0
import experiments.fattree.runs.trial.CheckK40C1
import experiments.fattree.runs.trial.CheckK40C2
import experiments.fattree.runs.trial.CheckK40C3
import experiments.fattree.runs.trial.CheckK40C4
import experiments.fattree.runs.trial.CheckK40C5
import experiments.fattree.runs.trial.CheckK40C6
import experiments.fattree.runs.trial.CheckK40C7

/-!
# Every edge router reaches an external prefix (40 pods)

The generic proof (`FatTreeProof.eventually_stable`) applies to any network that passes the
computed checks; `CheckK40*.lean` run them on the 40-pod fat tree by `native_decide`.
-/

namespace FatTree.Exits.K40

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  have hmem := FatTreeProof.mem_allS S hS hne h2
  have hnet : FatTreeProof.netCheckS network S = true := by
    obtain ⟨j, hj, hSj⟩ := FatTreeProof.allS_chunks S hmem
    have hall : ∀ j, j < 8 → (FatTreeProof.chunk j).all (FatTreeProof.netCheckS network) = true := by
      intro j hj
      match j, hj with
      | 0, _ => exact FatTreeProof.K40.chunk_ok_0
      | 1, _ => exact FatTreeProof.K40.chunk_ok_1
      | 2, _ => exact FatTreeProof.K40.chunk_ok_2
      | 3, _ => exact FatTreeProof.K40.chunk_ok_3
      | 4, _ => exact FatTreeProof.K40.chunk_ok_4
      | 5, _ => exact FatTreeProof.K40.chunk_ok_5
      | 6, _ => exact FatTreeProof.K40.chunk_ok_6
      | 7, _ => exact FatTreeProof.K40.chunk_ok_7
    exact List.all_eq_true.mp (hall j hj) S hSj
  exact FatTreeProof.eventually_stable ⟨hmem, hp, hnet, FatTreeProof.K40.step_ok⟩

end FatTree.Exits.K40
