import experiments.fattree.runs.trial.Compute
import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.EdgeValleyFree

/-!
# V for the fat tree with 40 pods under the policy `plain`

The proof is a converges-before graph (`FatTree.PlainProof.cbGraph`, a `SystemCBGraph`), whose
verification conditions are proved once for any network passing the checks `hypsB` and
`chainsB` (see `Graph.lean`); here the checks are evaluated on the network.
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model FatTree.PlainProof

/-- `edge0_0`. -/
def origin : Fin network.size := ⟨1200, by native_decide⟩

/-- The distances from `edge0_0` over the BGP sessions. -/
def distances : Array Nat := distArr network 1200

def dist (v : Fin network.size) : Nat := distances[v.val]!

def asIndex : Std.HashMap Nat Nat := asnIndex network

def asn (v : Fin network.size) : Nat := (asOf network v).getD 0

def asnInv (a : Nat) : Nat := asIndex.getD a 0

theorem hyps_ok : hypsB network origin dist asn asnInv = true := by native_decide

theorem chains_ok : chainsB network origin dist = true := by native_decide

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) :=
  valley_free_of (hyps_of _ _ _ _ hyps_ok) chains_ok

end FatTree.Plain.K40
