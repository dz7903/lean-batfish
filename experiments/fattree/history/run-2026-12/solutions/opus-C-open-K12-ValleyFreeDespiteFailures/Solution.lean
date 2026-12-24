import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the fat tree with 12 pods under the policy `open`

The proof is a CB-graph (`FatTree.Open.K12.Trial.G`, in `Graph.lean`) over symbolic
interfaces (`Defs.lean`) whose link conditions the SMT solver proves (`Links.lean`); the
fault tolerance comes from 6 link-disjoint chains to each edge router (`eventuallyStable_chains`).
See `NOTES.md`.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  Trial.main_thm F hF hk

end FatTree.Open.K12
