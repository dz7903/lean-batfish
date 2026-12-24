import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the proof

`Uall`: for each router, every route for the destination it can ever hold (a closure under
export, import and redistribution, as `Network.blockRouterCheck` checks it). `dist`: BFS distances
from `edge0_0` (router 12) along BGP sessions. `SS v`: the routes of `U v` for the destination of
AS-path length `dist v` (the shortest ones).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model FatTree

abbrev N := FatTree.Plain.K4.network
def blk (p : Prefix) : Bool := p == dst
def root : Nat := 12

def optRoute : EvalM (Option Route) → Option Route
  | .ok (some y) => if blk y.network then some y else none
  | _ => none

def attrOf (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

def impOpt (r : Router) (l : BgpLink) (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => (optRoute (Bgp.importRoute r.config l.session y)).toArray
  | _ => #[]

/-- The routes for the destination router `r` gets over `l` from `x` held by the sender `k`. -/
def sendRoutes (r : Router) (l : BgpLink) (k : Router) (x : Route) : Array Route :=
  impOpt r l (Bgp.exportRoute k.config l.session.reverse x) ++
   (if x.isBgpRoute then #[] else
     impOpt r l (Bgp.exportMainRibRoute k.config l.session.reverse x (attrOf k)))

def redist (r : Router) (x : Route) : Array Route :=
  match r.bgp with
  | none => #[]
  | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => acc ++ (optRoute (Bgp.redistribute r.config p pol mech x)).toArray
    | none => acc

def round (U : Array (Array Route)) (sets : Array (Std.HashSet Route))
    (front : Array (Array Route)) :
    Array (Array Route) × Array (Std.HashSet Route) × Array (Array Route) := Id.run do
  let mut U := U
  let mut sets := sets
  let mut newF : Array (Array Route) := Array.replicate N.size #[]
  for i in [0:N.size] do
    let r := N.routers[i]!
    let mut cand : Array Route := #[]
    for x in front[i]! do cand := cand ++ redist r x
    for l in r.bgpLinks do
      let k := N.routers[l.sender]!
      for x in front[l.sender]! do cand := cand ++ sendRoutes r l k x
    for y in cand do
      if !(sets[i]!.contains y) then
        sets := sets.modify i (·.insert y)
        U := U.modify i (·.push y)
        newF := newF.modify i (·.push y)
  return (U, sets, newF)

def closure : Nat → Array (Array Route) → Array (Std.HashSet Route) → Array (Array Route) →
    Array (Array Route)
  | 0, U, _, _ => U
  | n+1, U, sets, front =>
    if front.all (·.isEmpty) then U else
    let (U, sets, front) := round U sets front
    closure n U sets front

def U0 : Array (Array Route) := N.routers.map fun r => r.base.filter (blk ·.network)

def Uall : Array (Array Route) :=
  closure 40 U0 (U0.map fun a => a.foldl (·.insert ·) {}) U0

def UU (i : Nat) : Array Route := Uall[i]?.getD #[]

/-- No route from outside. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Distances -/

def relax (d : Array Nat) : Array Nat :=
  (Array.range N.size).map fun v =>
    N.routers[v]!.bgpLinks.foldl (fun m l => min m (d[l.sender]?.getD 1000 + 1)) (d[v]!)

def distArr : Array Nat :=
  Nat.repeat relax 25 ((Array.replicate N.size 1000).set! root 0)

def dist (v : Nat) : Nat := distArr[v]?.getD 1000

def lenOf (r : Route) : Nat := (r.bgp.getD {}).asPath.length

/-- The shortest routes for the destination router `v` can hold. -/
def SS (v : Nat) : Array Route :=
  (UU v).filter fun r => r.network == dst && r.isBgpRoute && lenOf r == dist v

/-- The routes for the destination among the base routes of `v`. -/
def CC (v : Nat) : Array Route := (N.routers[v]!.base).filter (·.network == dst)

def SC (v : Nat) : Array Route := CC v ++ SS v

end FatTree.Plain.K4.Sol
