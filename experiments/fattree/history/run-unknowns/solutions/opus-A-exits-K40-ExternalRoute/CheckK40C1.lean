import experiments.fattree.runs.trial.Main
import experiments.fattree.spec.exits.k40.Model

/-! The checks of the 40-pod fat tree for the tenant sets of chunk 1. -/

theorem FatTreeProof.K40.chunk_ok_1 :
    (FatTreeProof.chunk 1).all (FatTreeProof.netCheckS FatTree.Exits.K40.network) = true := by
  native_decide
