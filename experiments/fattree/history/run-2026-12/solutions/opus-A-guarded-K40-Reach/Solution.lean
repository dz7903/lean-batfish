import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Proof

/-!
# R. Every router reaches the destination (40 pods, policy `guarded`)

The general argument is in `Proof.lean` (`FatTree.Trial.reach_of_checks`); here the data it
needs for this network (leaves, candidate sets, ranks) is computed and checked by evaluation.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model FatTree.Trial

namespace Data

/-- `edge0_0`, which originates the destination. -/
def root : Nat := ((network.find? "edge0_0").map (·.val)).getD 0

def leaves : Array Bool := computeLeaves network root

def leaf (i : Nat) : Bool := leaves.getD i true

def cands : Array (Array Route) := computeC network leaves

def C (i : Nat) : Array Route := cands.getD i #[]

def rankArray : Array Nat := ranks network leaves C root 8

def rank (i : Nat) : Nat := rankArray.getD i infRank

theorem checks : allChecks network leaf C rank root = true := by native_decide

end Data

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  reach_of_checks Data.checks

end FatTree.Guarded.K40
