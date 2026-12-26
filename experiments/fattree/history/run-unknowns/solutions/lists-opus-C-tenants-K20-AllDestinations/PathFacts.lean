import LeanBatfishLib
import experiments.fattree.runs.trial.Data
import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.spec.Properties.Reach

/-!
# Facts on AS paths

The AS numbers of the fat tree: `edge<p>_<x>` is `4200000000 + 1000 p + 200 + x` (in decimal
`42000PP20X`), `aggr<p>_<i>` is `4200000000 + 1000 p + 100 + i` (`42000PP10I`) and `core<c>` is
`4200100000 + c`. What an AS on a path says about the prefix is opaque to the solver
(`OwnerAS`, `AggrOK`); which AS is of which tier is read from its decimal string by a regex.
-/

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The prefix `n` is the server subnet of `edge<p>_<x>`. Opaque to the solver. -/
def OwnerIs (p x : Nat) (n : Prefix) : Prop := n = serverSubnet p x

/-- The prefix `n` is the server subnet of an edge router of pod `p`. Opaque to the solver. -/
def OwnerInPod (p : Nat) (n : Prefix) : Prop := ∃ x, x < 10 ∧ n = serverSubnet p x

def edgeAS (p x : Nat) : Nat := 4200000000 + 1000 * p + 200 + x
def aggrAS (p i : Nat) : Nat := 4200000000 + 1000 * p + 100 + i
def coreAS (c : Nat) : Nat := 4200100000 + c

/-- The decimal strings of edge ASes. -/
def reEdgeAS : Regex := re% "^42000[0-9][0-9]20[0-9]$"
/-- The decimal strings of aggregation ASes. -/
def reAggrAS : Regex := re% "^42000[0-9][0-9]10[0-9]$"

/-- The edge AS `a` is the owner's of `n`. Opaque to the solver. -/
def OwnerAS (a : Nat) (n : Prefix) : Prop := ∃ p x, p < 20 ∧ x < 10 ∧ a = edgeAS p x ∧ OwnerIs p x n

/-- The aggregation AS `a` is of the pod of the owner of `n`. Opaque to the solver. -/
def AggrOK (a : Nat) (n : Prefix) : Prop := ∃ p i, p < 20 ∧ i < 10 ∧ a = aggrAS p i ∧ OwnerInPod p n

/-- An edge AS, by its last three digits. -/
def IsEdgeAS (a : Nat) : Prop := a % 1000 / 100 = 2

/-- An aggregation AS, by its last three digits. -/
def IsAggrAS (a : Nat) : Prop := a % 1000 / 100 = 1

/-- The edge ASes on the path are the owner's. -/
def EdgeOwn (path : AsPath) (n : Prefix) : Prop :=
  ∀ a, Bgp.AsPath.containsAs path a = true → IsEdgeAS a → OwnerAS a n

/-- The path has only edge ASes. -/
def OnlyEdges (path : AsPath) : Prop :=
  ∀ a, Bgp.AsPath.containsAs path a = true → IsEdgeAS a

/-- The ASes on a core's path: the owner, and aggregation routers of the owner's pod. -/
def CoreOwn (path : AsPath) (n : Prefix) : Prop :=
  ∀ a, Bgp.AsPath.containsAs path a = true → (IsEdgeAS a ∧ OwnerAS a n) ∨ (IsAggrAS a ∧ AggrOK a n)

/-- The path is empty, as far as the loop checks go. -/
def NoAS (path : AsPath) : Prop := ∀ a, Bgp.AsPath.containsAs path a = false

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol
open LeanBatfish

/-- The aggregation ASes of pod `q` are of the owner's pod. -/
def AggrOKs (q : Nat) (n : Prefix) : Prop :=
  AggrOK (aggrAS q 0) n ∧ AggrOK (aggrAS q 1) n ∧ AggrOK (aggrAS q 2) n ∧ AggrOK (aggrAS q 3) n ∧
  AggrOK (aggrAS q 4) n ∧ AggrOK (aggrAS q 5) n ∧ AggrOK (aggrAS q 6) n ∧ AggrOK (aggrAS q 7) n ∧
  AggrOK (aggrAS q 8) n ∧ AggrOK (aggrAS q 9) n

end FatTree.Tenants.K20.Sol

namespace FatTree.Tenants.K20.Sol
open LeanBatfish

/-- No aggregation AS of pod `q` is on the path. -/
def NoAggrOf (q : Nat) (path : AsPath) : Prop :=
  Bgp.AsPath.containsAs path (aggrAS q 0) = false ∧ Bgp.AsPath.containsAs path (aggrAS q 1) = false ∧
  Bgp.AsPath.containsAs path (aggrAS q 2) = false ∧ Bgp.AsPath.containsAs path (aggrAS q 3) = false ∧
  Bgp.AsPath.containsAs path (aggrAS q 4) = false ∧ Bgp.AsPath.containsAs path (aggrAS q 5) = false ∧
  Bgp.AsPath.containsAs path (aggrAS q 6) = false ∧ Bgp.AsPath.containsAs path (aggrAS q 7) = false ∧
  Bgp.AsPath.containsAs path (aggrAS q 8) = false ∧ Bgp.AsPath.containsAs path (aggrAS q 9) = false

end FatTree.Tenants.K20.Sol
