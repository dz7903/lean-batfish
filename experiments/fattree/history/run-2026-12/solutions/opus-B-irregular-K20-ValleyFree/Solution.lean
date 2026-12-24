import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Proof

/-!
# V. Every router reaches the destination along a valley-free path (20 pods, policy `irregular`)

The proof is a converges-before graph (`Sol.graph`, a `SystemCBGraph`), whose verification
conditions follow from checks computed on the network (`Sol.routers_ok`, `Sol.closure_ok`);
eventual stability is `SystemCBGraph.eventuallyStable` (in `Sol.valleyFree_of_checks`).
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Sol.valleyFree_of_checks (fun i => List.all_eq_true.mp Sol.routers_ok i (List.mem_finRange i))
    Sol.closure_ok

end FatTree.Irregular.K20
