import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Routes
import experiments.fattree.runs.trial.GenSound

/-!
# V. Every router reaches the destination along a valley-free path (12 pods, policy `irregular`)

The proof is a CB-graph (`Sol.graph`, a `SystemCBGraph` of `network.system`), and the property
is concluded by `SystemCBGraph.eventuallyStable` (`Sol.valleyFree_of`):

* the invariant: every router holds for the destination only routes of `Sol.U` (computed, and
  checked by `blockRouterCheck` through `step_block`), all of them valley-free;
* the converged predicates: `QF` (a router resolves the next hops of what it imports) and `QT`
  (it selects a BGP route for the destination that it sends on);
* the roots: `QF` at every router, `QT` at `edge0_0`; the edges: a router's `QT` gives its
  neighbor's `QT` over each link the route gets through (`edgesL`, checked by computation).

The facts about the network are checked by `native_decide`.
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model

namespace Sol

theorem e00_lt : 108 < network.size := by native_decide

/-- `edge0_0`. -/
def e00 : Fin network.size := ⟨108, e00_lt⟩

theorem c_idx : idxB network = true := by native_decide
theorem c_step : network.stepCheck = true := by native_decide
theorem c_block : blockB network U = true := by native_decide
theorem c_fwd : fwdB network = true := by native_decide
theorem c_conn : connB network R = true := by native_decide
theorem c_base : baseB network e00 = true := by native_decide
theorem c_uBgp : uBgpB network U e00 = true := by native_decide
theorem c_mp : mpB network = true := by native_decide
theorem c_ePol : ePolB network e00 = true := by native_decide
theorem c_e : eB network U e00 = true := by native_decide
theorem c_vf : vfAllB network U = true := by native_decide
theorem c_chains : chainsB network U R e00 = true := by native_decide

end Sol

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Sol.valleyFree_of_checks Sol.c_idx Sol.c_step Sol.c_block Sol.c_fwd Sol.c_conn Sol.c_base
    Sol.c_uBgp Sol.c_mp Sol.c_ePol Sol.c_e Sol.c_vf Sol.c_chains

end FatTree.Irregular.K12
