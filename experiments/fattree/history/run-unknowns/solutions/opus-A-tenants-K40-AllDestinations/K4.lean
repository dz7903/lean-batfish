import experiments.fattree.spec.tenants.k4.Model
import experiments.fattree.runs.trial.Gen

/-!
# The method on the fat tree with 4 pods

The statement of `FatTree.Tenants.K4.all_destinations`, proved with the certificates of
`Gen.lean` (a check of the method end to end; the 40-pod theorem is in `Solution.lean`).
-/

namespace Trial.K4

open LeanBatfish LeanBatfish.Model FatTree

theorem global : globalB FatTree.Tenants.K4.network = true := by native_decide

theorem dests : ∀ p < 4, ∀ x < 2,
    destCheck FatTree.Tenants.K4.network (outLinks FatTree.Tenants.K4.network)
      (serverSubnet p x) = true := by native_decide

theorem all_destinations (p x : Nat) (hp : p < 4) (hx : x < 2) :
    FatTree.Tenants.K4.network.system.EventuallyStable (Quiet FatTree.Tenants.K4.network)
      FatTree.Tenants.K4.network.init
      (Reach.Requirement FatTree.Tenants.K4.network (serverSubnet p x)) :=
  of_destCheck global (dests p hp x hx)

end Trial.K4
