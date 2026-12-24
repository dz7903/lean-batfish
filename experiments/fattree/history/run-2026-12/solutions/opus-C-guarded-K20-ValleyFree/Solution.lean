import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.CB

/-!
# V. Every router reaches the destination along a valley-free path (20 pods, policy `guarded`)

The proof is a converges-before graph (`FatTree.Guarded.K20.Sol.G`, in `CB.lean`) whose
invariant keeps every router's routes for the destination within a symbolic interface
(`Iface.lean`); the conditions on the links are proved by the SMT solver (`Links.lean`).
See `NOTES.md`.
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Sol.valley_free

end FatTree.Guarded.K20
