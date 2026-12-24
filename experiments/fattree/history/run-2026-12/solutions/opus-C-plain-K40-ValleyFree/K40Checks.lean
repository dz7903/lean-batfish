import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.runs.trial.Graph

/-!
# The checks on the topology and the configurations of the 40-pod fat tree (no route involved)
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model FatTree.PlainVF

theorem netCheck_ok : netCheck network = true := by native_decide
theorem e0Check_ok : e0Check network = true := by native_decide
theorem parentCheck_ok : parentCheck network = true := by native_decide

theorem tierFacts : TierFacts network where
  a0 := by native_decide
  ap := by native_decide
  c := by native_decide
  e0 := by native_decide

end FatTree.Plain.K40
