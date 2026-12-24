import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the CB-graph of the 4-pod fat tree under `plain`

* `blk`: the block of the destination prefix `dst` (10.0.0.0/24).
* `U k`: every route router `k` can ever hold for `dst` (all simple AS paths), computed layer by
  layer: layer 0 is `edge0_0`'s connected route and what it originates from it; layer `n+1` at a
  router is what it imports of the exports of layer `n` of its neighbors.
* `dist k`: the hop distance from router `k` to `edge0_0`.
* `G k`: the *good* routes of `k`: BGP routes of `U k` whose AS path is no longer than `dist k`.
* `Gm k`: what the main RIB may hold for `dst` once `k` converged.
-/

namespace FatTree.Plain.K4.CB

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def okSome : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- What router `r` imports over link `l` of what its neighbor sends of the routes `S` (through
`Bgp.exportRoute`, or `Bgp.exportMainRibRoute` for non-BGP routes). -/
def recvFrom (N : Network) (r : Router) (l : BgpLink) (S : Array Route) : Array Route :=
  match N.routers[l.sender]? with
  | some k => (S.filter (blk ·.network)).flatMap fun x =>
      let s := l.session.reverse
      let e1 := okSome (Bgp.exportRoute k.config s x)
      let e2 := if x.isBgpRoute then #[] else okSome (Bgp.exportMainRibRoute k.config s x fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?)
      (e1 ++ e2).flatMap fun y => okSome (Bgp.importRoute r.config l.session y)
  | none => #[]

/-- What router `r` originates of the routes `S` of its main RIB. -/
def originated (r : Router) (S : Array Route) : Array Route :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => acc ++ (S.filter (blk ·.network)).flatMap fun x =>
          okSome (Bgp.redistribute r.config p pol mech x)
      | none => acc
  | none => #[]

def layer0 (N : Network) : Array (Array Route) :=
  N.routers.map fun r =>
    let base := r.base.filter (blk ·.network)
    base ++ originated r base

def nextLayer (N : Network) (L : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r => r.bgpLinks.flatMap fun l => recvFrom N r l (L.getD l.sender #[])

def layers (N : Network) : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, _, acc => acc
  | n+1, L, acc => let L' := nextLayer N L; layers N n L' (acc.zipWith (· ++ ·) L')

/-- All routes for `dst`, by router. -/
def Uall : Array (Array Route) := let L := layer0 network; layers network 22 L L

def U (k : Nat) : Array Route := Uall.getD k #[]

/-- The index of `edge0_0`, the origin. -/
def origin : Nat := 12

def distTable : Array Nat := #[1, 1, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 0, 2, 4, 4, 4, 4, 4, 4]

def dist (k : Nat) : Nat := distTable.getD k 0

/-- The good routes of router `k`. -/
def G (k : Nat) : Array Route :=
  (U k).filter fun r => r.isBgpRoute && decide (r.asPath.length ≤ dist k)

/-- What the main RIB of router `k` may hold for `dst` once `k` converged. -/
def Gm (k : Nat) : Array Route := if k = origin then U k else G k

/-- The routes router `k` imports from the converged routes of its neighbors. -/
def Zin (k : Nat) : Array Route :=
  match network.routers[k]? with
  | some r => r.bgpLinks.flatMap fun l => recvFrom network r l (Gm l.sender)
  | none => #[]

/-- No peer outside the network announces anything. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

end FatTree.Plain.K4.CB
