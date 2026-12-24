import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Main

/-!
# VF. Edge routers keep valley-free paths to the destination when links fail (20 pods, policy `plain`)

The proof is in `Main.lean` (see `NOTES.md`).
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) :=
  Proof.main F hF hk

end FatTree.Plain.K20
