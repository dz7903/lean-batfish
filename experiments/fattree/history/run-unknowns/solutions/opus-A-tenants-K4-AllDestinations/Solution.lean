import experiments.fattree.spec.tenants.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Proof

/-!
# Every edge router reaches every server subnet (4 pods): the proof

See `NOTES.md` and `Proof.lean`.
-/

namespace FatTree.Tenants.K4

open LeanBatfish LeanBatfish.Model

theorem all_destinations (p x : Nat) (hp : p < 4) (hx : x < 2) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) :=
  Trial.eventually_reach _ (Trial.destB_all p hp x hx)

end FatTree.Tenants.K4
