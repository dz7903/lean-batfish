import experiments.fattree.runs.trial.Interfaces
import experiments.fattree.spec.tenants.k40.Model

/-!
# The links' conditions of the fat tree with 40 pods, edge → aggregation, receivers 1 mod 3

The links of this kind that the staged resolver supports keep the
interfaces of `Interfaces`, proved by the solver with one condition per class of links. (One
`link_classes` over all 64000 links ran out of memory; see `NOTES.md`.)
-/

namespace FatTree.Trial.K40

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The tenants of a destination: unused by the solver (an atom); a placeholder here. -/
def tenantsOf01 (_ : Prefix) : List Nat := []

def table01 : LinkTable (Nat × Nat × Nat) :=
  keepsTableChunk FatTree.Tenants.K40.network (configAt FatTree.Tenants.K40.snapshot) tenantsOf01 0 3 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option crush.timeout 60 in
set_option trace.smt.classes true in
link_classes table01_ok : table01 unfolding [keepsTableChunk, keepsTable, PreK, PostK, EdgeIf,
  AggrIf, CoreIf, DownIf, FromCoreIf, TOkA, DOWN]

end FatTree.Trial.K40
