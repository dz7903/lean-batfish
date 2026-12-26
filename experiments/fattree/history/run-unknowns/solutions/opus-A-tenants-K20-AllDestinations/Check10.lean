import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.runs.trial.Compute

/-! The checks for the destinations of indices 130 to 142 (`serverSubnet (j / 10) (j % 10)`). -/

namespace FatTree.Trial.K20

open LeanBatfish LeanBatfish.Model FatTree.Tenants.K20

theorem check10 : ((List.range' 130 13).all fun j =>
    destCheck network (serverSubnet (j / 10) (j % 10))) = true := by
  native_decide

end FatTree.Trial.K20
