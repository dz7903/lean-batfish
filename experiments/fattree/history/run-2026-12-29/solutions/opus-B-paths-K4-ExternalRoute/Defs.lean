import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# The interface of the CB-graph proof

Routers by index: `aggr<p>_<i>` is `2p+i`, `core<c>` is `8+c`, `edge<p>_<x>` is `12+2p+x`
(checked by `depth_ok`). Depth: 0 for cores, 1 for aggregation routers, 2 for edge routers.
-/

namespace FatTree.Paths.K4
open LeanBatfish LeanBatfish.Model FatTree

def depth (i : Nat) : Nat := if i < 8 then 1 else if i < 12 then 0 else 2

theorem depth_ok : (List.finRange network.size).all (fun i =>
    match tier (hostOf network i) with
    | some 0 => depth i.val == 2
    | some 1 => depth i.val == 1
    | some 2 => depth i.val == 0
    | _ => false) = true := by
  native_decide

/-- The local AS of router `i` (on its sessions). -/
def localAsOf (i : Nat) : Nat := ((network.routers[i]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

/-- The ASes of the routers above depth `d`. -/
def upAses (d : Nat) : List Nat :=
  ((List.range network.size).filter (fun i => depth i < d)).map localAsOf

/-- A down link: from depth `k` to depth `k + 1`. -/
def isDown (d : Nat) (l : BgpLink) : Bool := depth l.sender + 1 == depth d

/-- The class of AS paths the down link from `u` to `d` is closed to (from the route maps). -/
def linkClass (d u : Nat) : Nat :=
  match d, u with
  | 0, 9 => 1 | 0, 8 => 4 | 1, 10 => 8 | 1, 11 => 2
  | 2, 9 => 8 | 2, 8 => 7 | 3, 10 => 2 | 3, 11 => 8
  | 4, 8 => 5 | 4, 9 => 2 | 5, 11 => 4 | 5, 10 => 2
  | 6, 9 => 8 | 6, 8 => 3 | 7, 11 => 7 | 7, 10 => 3
  | 12, 0 => 2 | 12, 1 => 4 | 13, 1 => 7 | 13, 0 => 4
  | 14, 3 => 2 | 14, 2 => 7 | 15, 3 => 4 | 15, 2 => 5
  | 16, 4 => 5 | 16, 5 => 3 | 17, 4 => 1 | 17, 5 => 8
  | 18, 7 => 6 | 18, 6 => 1 | 19, 7 => 7 | 19, 6 => 6
  | _, _ => 0

/-- The CB-edges for class `t`: the down links open to it. -/
def edgeB (t : Nat) (d : Fin network.size) (l : BgpLink) : Bool := isDown d l && linkClass d l.sender != t

def rootB (i : Fin network.size) : Bool := depth i.val == 0

def isEdgeB (i : Fin network.size) : Bool := depth i.val == 2

theorem reach_all : ((List.range 8).map (· + 1)).all
    (fun t => network.reaches rootB (edgeB t) 2 isEdgeB) = true := by
  native_decide

/-- **The interface**: the routes router `i` may hold for the prefix `p` announced with AS paths of
class `t`. -/
structure Pt (p : Prefix) (t : Nat) (i : Nat) (r : Route) : Prop where
  net : r.network = p
  bgp : r.bgp.isSome = true
  gen : r.generated = false
  nr : r.nonRouting = false
  ext : r.communities.contains externalTag = true
  noexp : r.communities.contains Bgp.noExport = false
  noadv : r.communities.contains Bgp.noAdvertise = false
  down : depth i ≠ 0 → r.communities.contains downTag = true
  path : ∃ F asns : List Nat, r.asPath = ((F ++ 64500 :: asns).map AsSet.single).toArray ∧
    (∀ a ∈ F, a ∈ upAses (depth i)) ∧ ∀ a ∈ asns, 0 < a ∧ a < 4200000000
  cls : OfClass t r

end FatTree.Paths.K4
