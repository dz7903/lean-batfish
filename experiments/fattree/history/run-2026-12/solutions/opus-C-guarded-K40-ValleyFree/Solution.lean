import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.VfFinal

/-!
# V for the fat tree with 40 pods, policy `guarded`

Eventual stability from the CB-graph `Sol.G` (`SystemCBGraph.eventuallyStable`): every router's
`sel` predicate is connected (one chain per router, checked by computation), so from some time
on every router selects a route for the destination; every route it selects is in its
interface (the invariant), hence valley-free (`Sol.vf_iface`).
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] FatTree.Guarded.K40.network FatTree.Guarded.K40.snapshot

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) := by
  refine Sol.G.eventuallyStable (X := network.init) (fun v => Sol.inv_empty v) Sol.targets
    Sol.hconn _ ?_
  intro Y hinv hq i
  have hs := hq (i, .sel) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  obtain ⟨y, hy, hyn, -, -⟩ := hs
  refine ⟨⟨y, hy, hyn⟩, fun r hr => ?_⟩
  have hfit := (Every.ofKeepsP (hinv i).1).2.2.1 r hr.1
    (show Sol.blk r.network = true by rw [hr.2]; simp [Sol.blk])
  exact Sol.vf_iface i r hfit

end FatTree.Guarded.K40
