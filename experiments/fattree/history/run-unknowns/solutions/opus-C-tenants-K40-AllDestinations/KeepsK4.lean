import experiments.fattree.runs.trial.Interfaces
import experiments.fattree.spec.tenants.k4.Model

/-!
# The links' conditions of the fat tree with 4 pods (test of `Interfaces`)

Every BGP link the staged resolver supports keeps the interfaces, proved by the solver with one
condition per class of links. (Two links of this network use a community list of several lines,
which the resolver does not support; see `NOTES.md`.)
-/

namespace FatTree.Trial.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The tenants of a destination: unused by the solver (an atom); a placeholder here. -/
def tenantsOf (_ : Prefix) : List Nat := []

def table : LinkTable (Nat × Nat × Nat) :=
  keepsTable FatTree.Tenants.K4.network (configAt FatTree.Tenants.K4.snapshot) tenantsOf

set_option crush.timeout 30 in
link_classes table_ok : table unfolding [keepsTable, PreK, PostK, EdgeIf, AggrIf, CoreIf, DownIf,
  FromCoreIf, TOkA, DOWN]

end FatTree.Trial.K4
