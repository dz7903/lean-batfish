import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Check40

/-!
# Every edge router reaches an external prefix despite failures (40 pods)

`FatTreeProof.main_generic` proves the property for any network that passes four computed
checks; `Check40` evaluates them on the 40-pod model with `native_decide`.
-/

namespace FatTree.Exits.K40

open LeanBatfish LeanBatfish.Model

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 7) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) :=
  FatTreeProof.main_generic FatTreeProof.K40.step_check FatTreeProof.K40.safe_check
    FatTreeProof.K40.live_check FatTreeProof.K40.self_check p hp S hS hne h2 F hF W hk

end FatTree.Exits.K40
