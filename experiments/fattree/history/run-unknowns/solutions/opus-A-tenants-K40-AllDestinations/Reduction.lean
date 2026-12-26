import experiments.fattree.runs.trial.K40Global

/-!
# The 40-pod theorem, reduced to a computation

`all_destinations_of_checks` proves the statement of `FatTree.Tenants.K40.all_destinations`
from the certificate checks of the 800 destinations, a decidable proposition. Evaluating it is
what remains: about half an hour of evaluation per destination (see `NOTES.md`).
-/

namespace Trial.K40

open LeanBatfish LeanBatfish.Model FatTree

theorem all_destinations_of_checks
    (h : ∀ p < 40, ∀ x < 20, destCheck FatTree.Tenants.K40.network
      (outLinks FatTree.Tenants.K40.network) (serverSubnet p x) = true)
    (p x : Nat) (hp : p < 40) (hx : x < 20) :
    FatTree.Tenants.K40.network.system.EventuallyStable (Quiet FatTree.Tenants.K40.network)
      FatTree.Tenants.K40.network.init
      (Reach.Requirement FatTree.Tenants.K40.network (serverSubnet p x)) :=
  of_destCheck global (h p hp x hx)

end Trial.K40
