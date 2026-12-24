import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.LinksKeep
import experiments.fattree.runs.trial.LinksDeliver
import experiments.fattree.runs.trial.Origin

/-!
# RF for the fat tree with 20 pods, policy `open`

By a converges-before graph (`Sol.graph`), with symbolic interfaces whose link conditions the
SMT solver proves (`Sol.keep_vc`, `Sol.deliver_vc`), and ten link-disjoint chains to every
edge router (`Sol.certs_ok`). See `NOTES.md`.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) :=
  Sol.reach_of_vcs Sol.keep_vc Sol.deliver_vc Sol.orig_vc Sol.orig_exists F hF hk

end FatTree.Open.K20
