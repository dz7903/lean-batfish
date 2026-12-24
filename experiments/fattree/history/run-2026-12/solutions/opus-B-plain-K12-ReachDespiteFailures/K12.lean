import experiments.fattree.runs.trial.Check
import experiments.fattree.spec.plain.k12.Model

/-!
# The fat tree with 12 pods under `plain`: the origin, the distances, and the facts
-/

namespace FatTree.Sol.K12

open LeanBatfish LeanBatfish.Model FatTree.Plain.K12

/-- The index of `edge0_0`, which originates the destination. -/
def oIdx : Nat := (network.routers.findIdx? (·.config.hostname == "edge0_0")).getD 0

/-- One round of relaxation of the hop distances to `edge0_0` over the BGP sessions. -/
def relax (d : Array Nat) : Array Nat :=
  network.routers.mapIdx fun v r =>
    r.bgpLinks.foldl (fun m l => min m (d.getD l.sender 1000 + 1)) (d.getD v 1000)

/-- The hop distances to `edge0_0` (the fat tree's diameter is small; 8 rounds suffice). -/
def distArr : Array Nat := Nat.repeat relax 8 ((Array.replicate network.size 1000).set! oIdx 0)

def D (k : Nat) : Nat := distArr.getD k 1000

/-- The AS of each router, with its distance. -/
def asTable : Array (Nat × Nat) :=
  (network.routers.mapIdx fun v r => (r.bgpLinks.map (·.session.localAs)).toList.map (·, D v)).toList.flatten.toArray

end FatTree.Sol.K12
