import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Crossing

/-!
# Every branch router reaches an external prefix (4 regions)

The theorem follows from `Trial.of_routeFacts` (dynamics, liveness and safety of one router's
update, proved), the computed checks `Trial.K4.checks` and `Trial.K4.safeChecks`, and the facts
about single routes on single sessions `Trial.K4.crossing` (open).
-/

namespace Company.Regions.K4

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 6) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) :=
  Trial.of_routeFacts Trial.K4.checks Trial.K4.safeChecks hp
    (Trial.K4.routeFacts h1 h8 (Trial.K4.crossing p hp t h1 h8))

end Company.Regions.K4
