import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph

/-!
# V. Every router reaches the destination along a valley-free path (4 pods, policy `guarded`)

The proof is a converges-before graph (`VF.graph`, a `SystemCBGraph`), concluded by
`SystemCBGraph.eventuallyStable`:

* the invariant (`VF.Inv`): every router keeps the destination's block in its interface `VF.P`,
  a predicate on the rendering of the AS path and on communities (`KeepsBlockP`); the conditions
  about the routes the BGP links carry are proved by the SMT solver (`VF.links_vc`, by
  `link_classes`; `VF.origin_keep`);
* the converged predicates (`VF.Q`): the neighbors' addresses resolve in the main RIB (`false`), and the
  router selects a route for the destination that it sends on (`true`);
* the roots: every router reaches `false`; `edge0_0` reaches `true`, as it originates the
  destination (`VF.origin_deliver`, by the solver);
* the edges: along the links of `VF.deliverPairs`, which the solver shows deliver a route
  (`VF.links_vc`, the `deliver` conditions).

A selected route is in the router's interface, whose renderings are valley-free paths
(`VF.vf_of_P₀`).
-/

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model

namespace VF

open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The CB-graph. -/
def graph : SystemCBGraph network.system (Quiet network) Bool ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := (edges_ok e he).1
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := by
    subst hx
    obtain ⟨st, h, heq⟩ := update_eq v Y
    rw [heq]
    exact inv_step v Y hY h
  root_update r hr Y x hx hY hown := by
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨v, _, rfl⟩ | rfl
    · exact root_conn v Y
    · exact root_sel12 Y hY (hown false (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    subst hx
    have hform : e.own = [false] ∧ e.prem = true ∧ e.concl = true := by
      simp only [edges, List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he
      exact ⟨rfl, rfl, rfl⟩
    rw [hform.2.2]
    rw [hform.2.1] at hsrc
    exact edge_sel e he Y hY hsrc (hown false (by simp [hform.1]))

end VF

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) := by
  refine VF.graph.eventuallyStable (X := network.init) (fun _ => keepsBlockP_empty)
    ((List.finRange network.size).map (·, true)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact LeanBatfish.Theory.IndexedCBGraph.Connected.of_connected (VF.connected_ok v)
  · intro Y hY hQ i
    obtain ⟨r, hr, hrn, -⟩ := hQ (i, true) (by simp)
    refine ⟨⟨r, hr, hrn⟩, fun r' hr' => ?_⟩
    have hP := (Every.ofKeepsP (hY i)).2.2.1 r' hr'.1 (by simp [InBlock, VF.block, hr'.2])
    exact VF.vf_of_P₀ i hP.1

end FatTree.Guarded.K4
