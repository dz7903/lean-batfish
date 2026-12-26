import experiments.fattree.runs.trial.K20Global
import experiments.fattree.runs.trial.K20Pod0
import experiments.fattree.runs.trial.K20Pod1
import experiments.fattree.runs.trial.K20Pod2
import experiments.fattree.runs.trial.K20Pod3
import experiments.fattree.runs.trial.K20Pod4
import experiments.fattree.runs.trial.K20Pod5
import experiments.fattree.runs.trial.K20Pod6
import experiments.fattree.runs.trial.K20Pod7
import experiments.fattree.runs.trial.K20Pod8
import experiments.fattree.runs.trial.K20Pod9
import experiments.fattree.runs.trial.K20Pod10
import experiments.fattree.runs.trial.K20Pod11
import experiments.fattree.runs.trial.K20Pod12
import experiments.fattree.runs.trial.K20Pod13
import experiments.fattree.runs.trial.K20Pod14
import experiments.fattree.runs.trial.K20Pod15
import experiments.fattree.runs.trial.K20Pod16
import experiments.fattree.runs.trial.K20Pod17
import experiments.fattree.runs.trial.K20Pod18
import experiments.fattree.runs.trial.K20Pod19

/-!
# The method on the fat tree with 20 pods

The statement of `FatTree.Tenants.K20.all_destinations`, proved with the certificates of
`Gen.lean`, checked pod by pod (`K20Pod<p>.lean`).
-/

namespace Trial.K20

open LeanBatfish LeanBatfish.Model FatTree

theorem dests (p x : Nat) (hp : p < 20) (hx : x < 10) :
    destCheck FatTree.Tenants.K20.network (outLinks FatTree.Tenants.K20.network)
      (serverSubnet p x) = true := by
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pod0 x hx
  · exact pod1 x hx
  · exact pod2 x hx
  · exact pod3 x hx
  · exact pod4 x hx
  · exact pod5 x hx
  · exact pod6 x hx
  · exact pod7 x hx
  · exact pod8 x hx
  · exact pod9 x hx
  · exact pod10 x hx
  · exact pod11 x hx
  · exact pod12 x hx
  · exact pod13 x hx
  · exact pod14 x hx
  · exact pod15 x hx
  · exact pod16 x hx
  · exact pod17 x hx
  · exact pod18 x hx
  · exact pod19 x hx

theorem all_destinations (p x : Nat) (hp : p < 20) (hx : x < 10) :
    FatTree.Tenants.K20.network.system.EventuallyStable (Quiet FatTree.Tenants.K20.network)
      FatTree.Tenants.K20.network.init
      (Reach.Requirement FatTree.Tenants.K20.network (serverSubnet p x)) :=
  of_destCheck global (dests p x hp hx)

end Trial.K20
