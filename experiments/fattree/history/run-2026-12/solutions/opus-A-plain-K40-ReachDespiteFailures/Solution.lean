import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Instance40

/-!
# RF for the fat tree with 40 pods under `plain`

See `NOTES.md`. The proof is generic (`FatTreeProof.reach_of`), from facts about the network
checked by computation: `FatTreeProof.globalProp` (every router and session is plain eBGP, the
destination is originated only by `edge0_0`, ...) and the plane paths of every edge router.
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model FatTreeProof FatTreeProof.K40

theorem checks_global : globalProp FatTreeProof.K40.P := by native_decide

theorem checks_edges : ((List.finRange FatTreeProof.K40.P.N.size).all fun e =>
    !(FatTree.tier (FatTree.hostOf FatTreeProof.K40.P.N e) == some 0) ||
      e == FatTreeProof.K40.P.e00 || edgePathsB FatTreeProof.K40.P pathFor e) = true := by
  native_decide

theorem rAs_e00 : rAsN FatTreeProof.K40.P.N FatTreeProof.K40.P.e00.val = 4200000200 := by
  native_decide

theorem hyps : Hyps FatTreeProof.K40.P :=
  hyps_of _ checks_global (fun a h => by rw [rAs_e00]; exact dist0 a h)
    (by simp only [FatTreeProof.K40.P, pol0G, Fin.getElem_fin])

theorem paths : ∀ e, FatTree.IsEdge FatTreeProof.K40.P.N e → e ≠ FatTreeProof.K40.P.e00 →
    EdgePaths FatTreeProof.K40.P pathFor e := by
  intro e he hne
  have := List.all_eq_true.mp checks_edges e (List.mem_finRange e)
  have he' : (FatTree.tier (FatTree.hostOf FatTreeProof.K40.P.N e) == some 0) = true := by
    unfold FatTree.IsEdge at he; rw [he]; rfl
  rw [he'] at this
  have hne' : (e == FatTreeProof.K40.P.e00) = false :=
    Bool.eq_false_iff.mpr (fun h => hne (eq_of_beq h))
  rw [hne'] at this
  simp only [Bool.not_true, Bool.false_or] at this

  exact edgePaths_of FatTreeProof.K40.P pathFor e this

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  have h := reach_of (P := FatTreeProof.K40.P) hyps rfl pathFor paths
  simp only [FatTreeProof.K40.P, FatTreeProof.K40.N] at h
  exact h F hF hk

end FatTree.Plain.K40
