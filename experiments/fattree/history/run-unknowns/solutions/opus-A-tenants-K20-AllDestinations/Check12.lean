import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.runs.trial.Compute

/-! The checks for the destinations of indices 156 to 168 (`serverSubnet (j / 10) (j % 10)`). -/

namespace FatTree.Trial.K20

open LeanBatfish LeanBatfish.Model FatTree.Tenants.K20

theorem check12 : ((List.range' 156 13).all fun j =>
    destCheck network (serverSubnet (j / 10) (j % 10))) = true := by
  native_decide

end FatTree.Trial.K20
