import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Graph

/-!
# Every edge router reaches an external prefix (20 pods)

The property follows from the converges-before graph of `Graph.lean` (`FatTree.Trial.main`,
concluded by `SystemCBGraph.eventuallyStable`), once the fat tree passes the checks of
`Checks.lean` and `StepOk2.lean`, which are evaluated (`native_decide`), for each of the 72
lists of one or two tenants (`allS`).
-/

namespace FatTree.Trial

/-- One or two tenants among the 8 are one of `allS`. -/
theorem mem_allS {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    S ∈ allS := by
  unfold allS
  match S, hS, hne, h2 with
  | [a], hS, _, _ =>
    have ha := hS a (by simp)
    refine List.mem_append_left _ (List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩)
    simp only [List.cons.injEq, and_true]
    omega
  | [a, b], hS, _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a - 1, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b - 1, List.mem_range.mpr (by omega), ?_⟩⟩)
    simp only [List.cons.injEq, and_true]
    omega
  | _ :: _ :: _ :: _, _, _, h2 => simp at h2

theorem routersOk_k20 : routersOk FatTree.Exits.K20.network = true := by native_decide

theorem stepCheck2_k20 : FatTree.Exits.K20.network.stepCheck2 = true := by native_decide

theorem sOk_k20 : allS.all (sOk FatTree.Exits.K20.network) = true := by native_decide

end FatTree.Trial

namespace FatTree.Exits.K20

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) :=
  FatTree.Trial.main network p hp S FatTree.Trial.routersOk_k20 FatTree.Trial.stepCheck2_k20
    (List.all_eq_true.mp FatTree.Trial.sOk_k20 S (FatTree.Trial.mem_allS hS hne h2))

end FatTree.Exits.K20
