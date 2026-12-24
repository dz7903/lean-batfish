import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.CB

/-!
# V. Every router reaches the destination along a valley-free path, whatever comes from outside (4 pods, policy `open`)

The proof is a converges-before graph (`FatTree.Open.K4.Sol.G`, in `CB.lean`):

* the invariant (`Inv.lean`) bounds what each router holds for the destination by a computed
  set of valley-free routes (`Data.lean`); the WAN's announcements for the destination are
  rejected by the cores' import policy (`Wan.lean`);
* the converged predicates (`Graph.lean`) say that each router selects a route for the
  destination, from the origin `edge0_0` up to the cores and down to every pod.

Eventual stability is `SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) := by
  refine Sol.G.eventuallyStable (X := network.init) (fun v => Sol.inv_empty v) Sol.targets
    (fun f hf => LeanBatfish.Theory.IndexedCBGraph.Connected.of_connected
      (List.all_eq_true.mp Sol.connected_ok f hf)) _ ?_
  exact fun Y hY hQ => Sol.requirement Y hY hQ

end FatTree.Open.K4
