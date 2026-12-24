import experiments.fattree.runs.trial.Compute
import experiments.fattree.spec.guarded.k40.Model

/-! The computed data for the fat tree with 40 pods. -/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model FatTree.Sol

/-- The routes for the destination each router may hold. -/
def Ut : Array (Array Route) := closedH network

def U (i : Nat) : Array Route := Ut.getD i #[]

/-- Levels and parent links of the routers, from `edge0_0`. -/
def tab : Array (Option (Nat × Nat)) := levels network U (rootOf network) 10

end FatTree.Guarded.K40.Sol
