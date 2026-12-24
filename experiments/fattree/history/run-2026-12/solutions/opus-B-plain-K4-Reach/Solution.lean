import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Proof

/-!
# R. Every router reaches the destination (4 pods, policy `plain`)

A CB-graph of the network (`SystemCBGraph`), with two predicates per router:

* `false` (`Sol.QBase`): the next hops of the router's sessions resolve in its main RIB, and
  `edge0_0` holds its connected route for the destination. A CB-root at every router.
* `true` (`Sol.QRoute`): the router holds for the destination only shortest routes in its best
  paths and main RIB, and has a best path for it that it advertises. A CB-root at `edge0_0`
  (from its `base`), and a CB-edge from each other router's parent, one hop closer to
  `edge0_0` (from the router's own `base`).

The invariant (`Sol.Inv`) bounds the routes for the destination a router may hold to a
computed finite set, and keeps every route usable for forwarding. Eventual stability is
`SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The CB-graph. -/
def cbGraph : SystemCBGraph network.system (Quiet network) Bool {} where
  Inv := Sol.Inv
  Q v i x := if i then Sol.QRoute v x else Sol.QBase v x
  roots := Sol.roots
  edges := Sol.edges
  edge_ne e he := by
    simp only [Sol.edges, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨v, he⟩ := he
    split at he
    · cases he
    · rename_i hv
      split at he
      · cases he
        intro h
        have := congrArg Fin.val h
        exact (Sol.edgeOk_parts (Sol.edgeOk_all v hv)).2.1 this
      · cases he
  inv_empty v := Sol.inv_empty v
  inv_update v Y x hx hY := Sol.inv_update Sol.routerOk_all Sol.stepCheck_ok v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [Sol.roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_filter, beq_iff_eq] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Sol.base_update Sol.routerOk_all Sol.stepCheck_ok v Y x hx hY Sol.originOk_true
    · have hb := hown false (by simp)
      exact Sol.origin_update Sol.routerOk_all Sol.stepCheck_ok v hv Y x hx hY hb
        Sol.originOk_true
  edge_update e he Y x hx hY hprem hown := by
    simp only [Sol.edges, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨v, he⟩ := he
    split at he
    · cases he
    · rename_i hv
      split at he
      · cases he
        have hb := hown false (by simp)
        exact Sol.edge_update Sol.routerOk_all Sol.stepCheck_ok Sol.edgeOk_all v _ hv rfl Y x hx
          hY hprem hb
      · cases he

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine cbGraph.eventuallyStable (X := network.init) (fun v => Sol.inv_empty v)
    ((List.finRange network.size).map fun v => (v, true)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact Sol.connected_all v
  · intro Y _ hQ i
    have := hQ (i, true) (by simp)
    obtain ⟨_, _, y, hy, hynet, _⟩ := this
    exact ⟨y, hy, hynet⟩

end FatTree.Plain.K4
