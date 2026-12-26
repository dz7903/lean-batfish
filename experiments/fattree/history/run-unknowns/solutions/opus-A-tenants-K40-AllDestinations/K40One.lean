import experiments.fattree.runs.trial.K40Global

/-!
# One destination of the fat tree with 40 pods

The requirement for the server subnet of `edge0_0`, by the certificate of `Gen.lean`: a
demonstration that the method applies at 40 pods. One destination takes tens of minutes of
evaluation, so the 800 of `all_destinations` are out of reach (see `NOTES.md`).
-/

namespace Trial.K40

open LeanBatfish LeanBatfish.Model FatTree

theorem dest00 : destCheck FatTree.Tenants.K40.network (outLinks FatTree.Tenants.K40.network)
    (serverSubnet 0 0) = true := by native_decide

theorem reach00 :
    FatTree.Tenants.K40.network.system.EventuallyStable (Quiet FatTree.Tenants.K40.network)
      FatTree.Tenants.K40.network.init
      (Reach.Requirement FatTree.Tenants.K40.network (serverSubnet 0 0)) :=
  of_destCheck global dest00

end Trial.K40
