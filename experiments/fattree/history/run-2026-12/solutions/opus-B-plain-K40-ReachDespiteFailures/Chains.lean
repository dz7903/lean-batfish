import experiments.fattree.runs.trial.CBG
import Std.Data.HashMap

/-!
# Chains of the fat tree, by construction

Untrusted: the certificate that `chainsOk` checks. For the edge router `edge<p>_<x>`, chain
`i < 20` goes `edge0_0 → aggr0_i → core(20 i) → aggr<p>_i → edge<p>_<x>` (or
`edge0_0 → aggr0_i → edge0_<x>` in pod 0); `edge0_0` itself needs only its CB-root.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- What the chains are built from: router indices by hostname, edge positions by link. -/
structure ChainIndex where
  byHost : Std.HashMap String Nat
  byLink : Std.HashMap (Nat × Nat) Nat

def ChainIndex.make (N : Network) (E : List (Edge N.size Idx)) : ChainIndex where
  byHost := (N.routers.toList.zipIdx).foldl (fun m (r, i) => m.insert r.config.hostname i) {}
  byLink := (E.zipIdx).foldl (fun m (e, j) => m.insert (e.src.val, e.dst.val) j) {}

/-- The chains of the router with hostname `host`, for `k` pods. -/
def ChainIndex.chains (C : ChainIndex) (rootPos : Nat) (k : Nat) (host : String) : List Chain :=
  let h := fun (s : String) => C.byHost.getD s 0
  let e := fun (a b : String) => C.byLink.getD (h a, h b) 0
  let half := k / 2
  if host == "edge0_0" then (List.range half).map fun _ => { root := rootPos, edges := [] }
  else
    let parts := (((host.drop 4).toString).splitOn "_").map (·.toNat!)
    match parts with
    | [p, x] =>
      (List.range half).map fun i =>
        let a0 := s!"aggr0_{i}"
        if p == 0 then
          { root := rootPos, edges := [e "edge0_0" a0, e a0 s!"edge0_{x}"] }
        else
          let c := s!"core{i * half}"
          let ap := s!"aggr{p}_{i}"
          { root := rootPos, edges := [e "edge0_0" a0, e a0 c, e c ap, e ap host] }
    | _ => []

end FatTree.Trial
