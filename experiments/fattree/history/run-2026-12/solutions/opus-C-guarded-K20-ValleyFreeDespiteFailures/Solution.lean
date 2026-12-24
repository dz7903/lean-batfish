import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Facts

/-!
# VF for the fat tree with 20 pods, policy `guarded`

A converges-before graph (`Main.lean`, `SystemCBGraph`) whose invariant keeps every router's
routes for the destination within a symbolic interface (`Interfaces.lean`, `KeepsBlockP`), with
the links' verification conditions proved by the SMT solver (`Table.lean`, `link_classes`;
`Origin.lean`, `route_vc`). Ten link-disjoint chains lead to every edge router
(`eventuallyStable_chains`), so any nine failed links leave one. The interfaces' AS-path regexes
give valley-freeness (`Render.lean`).
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  Trial.vf_generic Trial.net_facts Trial.live_facts Trial.chains_ok
    (Trial.hvf_of Trial.host_tiers Trial.tier_map) F hF hk

end FatTree.Guarded.K20
