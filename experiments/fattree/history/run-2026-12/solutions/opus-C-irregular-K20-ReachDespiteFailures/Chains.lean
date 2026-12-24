import experiments.fattree.runs.trial.Graph

/-!
# Fault tolerance: ten link-disjoint chains to every edge router

Every edge router's `sel` ends ten pairwise link-disjoint chains of the CB-graph (found by
`findChains`, checked by `chainsOk`), so any nine failed links leave one.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The predicates the requirement needs: `sel` of every edge router. -/
def targets : List (Fin n × Pred) :=
  (List.finRange n).filterMap fun (v : Fin n) =>
    if role v.val == .edge || role v.val == .origin then some (v, .sel) else none

/-- The chains, found by search (not trusted: `chainsOk` checks them). -/
def cert (f : Fin n × Pred) : List Chain := findChains roots edgesL 10 f.1 f.2

theorem chains_ok : targets.all (fun f => chainsOk roots edgesL 9 f.1 f.2 (cert f)) = true := by
  native_decide

end FatTree.Irregular.K20.Sol
