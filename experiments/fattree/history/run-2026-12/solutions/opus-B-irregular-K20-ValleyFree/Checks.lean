import experiments.fattree.runs.trial.Defs

/-!
# The checks on the network, by computation

`routerCheck` on every router, and the closure of the CB-graph's roots and edges, which
contains the selection predicate of every router.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Theory IndexedCBGraph

theorem routers_ok :
    (List.finRange network.size).all (routerCheck network U) = true := by
  native_decide

theorem closure_ok :
    (List.finRange network.size).all (fun v =>
      decide ((v, Idx.sel) ∈ closure (rootsOf network) (edgesOf network U) 8)) = true := by
  native_decide

end FatTree.Irregular.K20.Sol
