import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.runs.trial.CertFacts

/-!
# The checks on the fat tree with 20 pods, by evaluation
-/

namespace FatTreeProof.K20

open LeanBatfish LeanBatfish.Model FatTree

theorem cert : certB FatTree.Exits.K20.network = true := by native_decide

theorem noSelf : noSelfB FatTree.Exits.K20.network = true := by native_decide

theorem safe : safeB FatTree.Exits.K20.network = true := by native_decide

theorem live : liveB FatTree.Exits.K20.network = true := by native_decide

theorem stepOk : LeanBatfish.Policy.NF2.Network.stepCheck2 FatTree.Exits.K20.network = true := by
  native_decide

end FatTreeProof.K20
