import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Assemble

/-!
# V. Every router reaches the destination along a valley-free path (4 pods, policy `irregular`)

The proof is a converges-before graph (`Trial.cbGraph`, a `SystemCBGraph`) with symbolic
interfaces (`Trial.Iface`) whose link conditions the SMT solver proves; see `NOTES.md`.
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Trial.valley_free_cb

end FatTree.Irregular.K4
