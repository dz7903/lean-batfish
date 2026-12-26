import experiments.fattree.runs.trial.Main
import experiments.fattree.spec.exits.k40.Model

/-! The 40-pod fat tree's updates never fail. -/

theorem FatTreeProof.K40.step_ok :
    LeanBatfish.AclOk.Model.stepCheck' FatTree.Exits.K40.network = true := by
  native_decide
