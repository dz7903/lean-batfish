import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Final

/-!
# Every branch router reaches an external prefix (4 regions)

The proof is in `Final.lean` (`Company.Trial.main`), from checks computed on the network:
the routers' policies and sessions (`netCheck`), the connected routes that resolve next hops
(`readyCheck`), the ASes of the sessions (`asCheck`), the meaning of the AS-path access lists
(`aclTable`), and, for each class, a link down to every router along which routes of the class
are accepted (`liveCheck`).
-/

namespace Company.Trial

theorem netCheck_ok : netCheck = true := by native_decide
theorem readyCheck_ok : readyCheck = true := by native_decide
theorem asCheck_ok : asCheck = true := by native_decide
theorem aclTable_ok : aclTable.all (fun x => verifyAcl x.1 x.2) = true := by native_decide
theorem liveCheck_ok : [1, 2, 3, 4, 5, 6].all liveCheck = true := by native_decide

end Company.Trial

namespace Company.Regions.K4

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 6) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hl : Company.Trial.liveCheck t = true := by
    have := Company.Trial.liveCheck_ok
    simp only [List.all_eq_true] at this
    exact this t (by simp; omega)
  exact Company.Trial.main Company.Trial.netCheck_ok Company.Trial.readyCheck_ok Company.Trial.asCheck_ok
    Company.Trial.aclTable_ok hl h1 h8 hp

end Company.Regions.K4
