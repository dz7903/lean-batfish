import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Final

/-!
# V. Edge routers reach the destination along valley-free paths (12 pods, policy `plain`)

The proof is a converges-before graph (`Proof.cbGraph`, `CB.lean`): its invariant keeps every
router's routes for the destination within a symbolic interface (`KeepsBlockP` with
`Proof.Iface`, whose link conditions the SMT solver proves class by class, `LinksVc.lean`), its
roots and edges make every router select a route of the length of its shortest path to
`edge0_0`, and the requirement follows from the converged predicates (`Final.lean`).
-/

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) := by
  refine Proof.cbGraph.eventuallyStable (X := network.init) (fun _ => keepsBlockP_empty)
    ((List.finRange network.size).map fun v => (v, Proof.Idx.dst)) ?_ _ ?_
  · intro f hf
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hf
    exact Proof.connected_dst v
  · intro Y hY hQ
    exact Proof.requirement Y hY fun v =>
      hQ (v, .dst) (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

end FatTree.Plain.K12
