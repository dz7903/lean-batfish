import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Graph

/-!
# R. Every router reaches the destination (20 pods, policy `plain`)

A converges-before graph of the network (`Proof.graphOf`, a `SystemCBGraph`), with two
predicates per router:

* `conn`: its main RIB resolves the addresses of its BGP sessions (a CB-root at every router);
* `reach`: it selects a route for the destination, and every route it selects for it has at
  most `dist` ASes, its distance to `edge0_0` (a CB-root at `edge0_0`, and a CB-edge over every
  session from a neighbor one hop closer to `edge0_0`).

The invariant: every best path for the destination has an AS path that is a walk toward
`edge0_0` (so a short one never contains the AS of a router farther away), and the main RIB's
other routes for the destination are base routes.

Here: the network passes the checks (`networkB`, computed), `edge0_0` originates the
destination, every predicate `reach` is connected to the CB-roots (one chain each, checked by
`chainsOk`), and `SystemCBGraph.eventuallyStable` concludes.
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open FatTree.Plain.K20.Proof

theorem networkB_ok : networkB network = true := by native_decide

theorem size_eq : network.size = 500 := by native_decide

/-- `edge0_0`. -/
def origin : Fin network.size := ⟨300, by rw [size_eq]; decide⟩

theorem originB_ok : originB network origin = true := by native_decide

/-- One chain of CB-edges from a CB-root to each target, found by search. -/
def cert (f : Fin network.size × Idx) : List Chain :=
  findChains (rootsOf network origin) (edgesOf network) 1 f.1 f.2

theorem chains_ok : (targetsOf network).all (fun f =>
    chainsOk (rootsOf network origin) (edgesOf network) 0 f.1 f.2 (cert f)) = true := by
  native_decide

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  (graphOf networkB_ok origin originB_ok).eventuallyStable
    (fun _ => ⟨by simp [Network.init], by simp [Network.init]⟩)
    (targetsOf network) (connected_of_chains networkB_ok origin originB_ok cert chains_ok) _
    fun Y _ hQ => requirement_of networkB_ok origin originB_ok Y hQ

end FatTree.Plain.K20
