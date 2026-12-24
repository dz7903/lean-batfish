import experiments.fattree.runs.trial.Checks

/-! The chains of links from `edge0_0` to every edge router, checked by computation. -/

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model

def idx (t : Nat × Nat × Nat) : Nat := ((List.range 500).find? (fun i => decode i == t)).getD 0

def hasLinkB (j k : Nat) : Bool := (rtr j).bgpLinks.any (·.sender == k)

/-- The group of a link for target edge router `(p, x)`: the index of the aggregation routers
of the chains it belongs to. -/
def g1 (p x : Nat) : Nat × Nat × Nat → Nat × Nat × Nat → Option Nat
  | (0, 0, 0), (1, 0, i) => some i
  | (1, 0, i), (2, _, c) => if c / 10 = i then some i else none
  | (2, _, c), (1, q, i) => if q = p ∧ c / 10 = i then some i else none
  | (1, q, i), (0, q', x') => if q = p ∧ q' = p ∧ x' = x then some i else none
  | _, _ => none

def grp (p x u v : Nat) : Option Nat :=
  match g1 p x (decode u) (decode v) with
  | some i => some i
  | none => g1 p x (decode v) (decode u)

/-- Link from `k` to `j` (`j` receives from `k`), in group `i`. -/
def hopB (p x i k j : Nat) : Bool :=
  hasLinkB j k && dist j == dist k + 1 && j != e00 && decide (j < 500) && decide (k < 500) &&
  grp p x k j == some i && grp p x j k == some i

def chainB (p x i : Nat) : Bool :=
  let E := idx (0, p, x)
  let A := idx (1, 0, i)
  if p = 0 then
    x == 0 || (hopB p x i e00 A && hopB p x i A E)
  else
    let C := idx (2, 0, 10 * i)
    let B := idx (1, p, i)
    hopB p x i e00 A && hopB p x i A C && hopB p x i C B && hopB p x i B E

theorem chains_ok : ∀ p < 20, ∀ x < 10, ∀ i < 10, chainB p x i = true := by native_decide

def edgeB (j : Nat) : Bool :=
  tierN j != some 0 ||
    ((decode j).1 == 0 && decide ((decode j).2.1 < 20) && decide ((decode j).2.2 < 10) &&
      idx (decode j) == j)

theorem edges_ok : ∀ j < 500, edgeB j = true := by native_decide

theorem idx_e00 : idx (0, 0, 0) = e00 := by native_decide

end FatTree.Plain.K20.Proof
