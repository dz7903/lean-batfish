import experiments.fattree.runs.trial.Checks

/-!
# The parameters of the proof, computed from the network
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model

/-- Distances from router `src` over the BGP sessions, by rounds of relaxation. -/
def distArr (N : Network) (src : Nat) (rounds : Nat := 8) : Array Nat :=
  let init := (Array.replicate N.size 1000).set! src 0
  (List.range rounds).foldl (fun D _ => (List.range N.size).foldl (fun D v =>
    let m := (N.routers[v]!).bgpLinks.foldl (fun m l => min m (D.getD l.sender 1000 + 1)) (D.getD v 1000)
    D.set! v m) D) init

/-- The routers by their AS. -/
def asnIndex (N : Network) : Std.HashMap Nat Nat :=
  (List.finRange N.size).foldl (fun m v => m.insert ((asOf N v).getD 0) v.val) {}

end FatTree.PlainProof
