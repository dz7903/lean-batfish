import experiments.fattree.spec.guarded.k40.Model

/-! # `edge0_0` in the fat tree with 40 pods -/

set_option maxRecDepth 100000

namespace FatTree.Guarded.K40.Proof

open LeanBatfish LeanBatfish.Model

theorem k0_lt : 1200 < network.size := by native_decide

/-- `edge0_0`. -/
def k0 : Fin network.size := ⟨1200, k0_lt⟩

end FatTree.Guarded.K40.Proof
