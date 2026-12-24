import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Net

/-!
# Computed facts about the fat tree with 20 pods, policy `irregular`

* `U i`: the routes for the destination that router `i` may ever hold, a closure computed by
  exporting and importing along every session (`blockRouterCheck` checks it).
* The checks of the liveness argument: which sessions carry the destination's routes
  (`chainOK`), and the branches each edge router can learn the destination along.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model FatTree.Sol

abbrev N : Network := network


def genPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

def optL : EvalM (Option Route) → List Route
  | .ok (some y) => if blk y.network then [y] else []
  | _ => []

/-- What router `r` derives from the new routes `fr` of itself and of its senders. -/
def derive (fr : Array (List Route)) (r : Router) : List Route :=
  let own := match r.bgp with
    | some p => (bgpOrigination r.config p).flatMap fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => fr[r.index]!.flatMap fun x => optL (Bgp.redistribute r.config p pol mech x)
      | none => []
    | none => []
  let recv := r.bgpLinks.toList.flatMap fun l =>
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      fr[l.sender]!.flatMap fun x =>
        (match Bgp.exportRoute k.config s x with
          | .ok (some y) => optL (Bgp.importRoute r.config l.session y)
          | _ => []) ++
        (if x.isBgpRoute then [] else match Bgp.exportMainRibRoute k.config s x (genPol k) with
          | .ok (some y) => optL (Bgp.importRoute r.config l.session y)
          | _ => [])
    | none => []
  own ++ recv

def addNew (U : Array Route) (ys : List Route) : Array Route × List Route :=
  ys.foldl (fun (U, nw) y => if U.contains y then (U, nw) else (U.push y, y :: nw)) (U, [])

def semi : Nat → Array (Array Route) → Array (List Route) → Array (Array Route)
  | 0, U, _ => U
  | n+1, U, fr =>
    if fr.all (·.isEmpty) then U else
    let res := N.routers.map fun r => addNew U[r.index]! (derive fr r)
    semi n (res.map (·.1)) (res.map (·.2))

def start : Array (Array Route) × Array (List Route) :=
  let res := N.routers.map fun r => addNew #[] (r.base.toList.filter (blk ·.network))
  (res.map (·.1), res.map (·.2))

def Utab : Array (Array Route) := semi 20 start.1 start.2

/-- The routes for the destination router `i` may hold. -/
def U (i : Nat) : Array Route := Utab[i]?.getD #[]


def e00 : Nat := 300

def hostIdx (h : String) : Nat := (N.routers.findIdx? (·.config.hostname == h)).getD 0
def aggrIdx (p j : Nat) : Nat := hostIdx s!"aggr{p}_{j}"
def edgeIdx (p x : Nat) : Nat := hostIdx s!"edge{p}_{x}"
def coreIdx (c : Nat) : Nat := hostIdx s!"core{c}"

end FatTree.Irregular.K20.Sol

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model FatTree.Sol

/-! ## Branches: how edge router `edge<p>_<x>` learns the destination through aggregation `j` -/

def coresOfC (p j : Nat) : List Nat :=
  ((List.range 10).map fun c => coreIdx (10 * j + c)).filter fun c =>
    chainOK N U (aggrIdx 0 j) c && chainOK N U c (aggrIdx p j)

def coresTab : Array (Array (List Nat)) :=
  (Array.range 20).map fun p => (Array.range 10).map fun j => coresOfC p j

/-- The cores through which `aggr0_j` reaches `aggr<p>_j`. -/
def coresOf (p j : Nat) : List Nat := (coresTab[p]?.bind (·[j]?)).getD []

/-- The links of the branch through aggregation `j`, for edge router `edge<p>_<x>`. -/
def branchLinks (p x j : Nat) : List (Nat × Nat) :=
  if p == 0 then [(e00, aggrIdx 0 j), (aggrIdx 0 j, edgeIdx 0 x)]
  else (e00, aggrIdx 0 j) :: (aggrIdx p j, edgeIdx p x) ::
    (coresOf p j).flatMap fun c => [(aggrIdx 0 j, c), (c, aggrIdx p j)]

/-- The branch that a link belongs to. -/
def owner (p x : Nat) (l : Nat × Nat) : Option Nat :=
  (List.range 10).find? fun j => (branchLinks p x j).contains l || (branchLinks p x j).contains l.swap

def notE00 (i : Nat) : Bool := i < N.size && i != e00

def branchCheck (p x j : Nat) : Bool :=
  chainOK N U e00 (aggrIdx 0 j) && notE00 (aggrIdx 0 j) && notE00 (edgeIdx p x) &&
  (if p == 0 then chainOK N U (aggrIdx 0 j) (edgeIdx 0 x)
   else chainOK N U (aggrIdx p j) (edgeIdx p x) && notE00 (aggrIdx p j) &&
     !(coresOf p j).isEmpty && (coresOf p j).all (fun c => notE00 c &&
       chainOK N U (aggrIdx 0 j) c && chainOK N U c (aggrIdx p j))) &&
  (branchLinks p x j).all fun l => owner p x l == some j && owner p x l.swap == some j

/-- The edge routers other than `edge0_0`. -/
def edges : List (Nat × Nat) :=
  ((List.range 20).flatMap fun p => (List.range 10).map fun x => (p, x)).filter (· != (0, 0))

def edgeCheck : Bool := edges.all fun (p, x) => (List.range 10).all fun j => branchCheck p x j

/-- Every edge router is `edge0_0` or one of `edges`. -/
def edgeNames : Bool :=
  (List.range N.size).all fun i =>
    if h : i < N.size then
      FatTree.tier (FatTree.hostOf N ⟨i, h⟩) != some 0 || i == e00 ||
        edges.any fun (p, x) => edgeIdx p x == i
    else true

def allChecks : Bool :=
  N.stepCheck && e00 < N.size && hostIdx "edge0_0" == e00 &&
  (List.range N.size).all (routerCheck N U e00) && edgeCheck && edgeNames

end FatTree.Irregular.K20.Sol
