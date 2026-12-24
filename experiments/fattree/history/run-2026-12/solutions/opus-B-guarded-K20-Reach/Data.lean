import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# The routes each router may hold for the destination

`Uarr`: for each router, a finite list of the routes for `FatTree.dst` it may ever hold,
computed as a fixpoint of what routers originate and send each other (the same steps that
`Network.blockRouterCheck` checks).
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination only. -/
def block (p : Prefix) : Bool := p == FatTree.dst

def addR (acc : Array Route) (y : Route) : Array Route :=
  if block y.network && !acc.contains y then acc.push y else acc

def addOpt (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => addR acc y
  | _ => acc

/-- The generated-route attribute policies, as `sendFitsB` passes them. -/
def genAttr (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round for router `r`, from the current lists `U`. -/
def growOne (N : Network) (U : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut acc := U.getD r.index #[]
  for y in r.base do acc := addR acc y
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in U.getD r.index #[] do
          if block x.network then acc := addOpt acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := N.routers[l.sender]? then
      let s := l.session.reverse
      for x in U.getD l.sender #[] do
        if block x.network then
          match Bgp.exportRoute k.config s x with
          | .ok (some y) => acc := addOpt acc (Bgp.importRoute r.config l.session y)
          | _ => pure ()
          if !x.isBgpRoute then
            match Bgp.exportMainRibRoute k.config s x (genAttr k) with
            | .ok (some y) => acc := addOpt acc (Bgp.importRoute r.config l.session y)
            | _ => pure ()
  return acc

def growAll (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (growOne N U)

def iterU (N : Network) : Nat → Array (Array Route)
  | 0 => N.routers.map fun _ => #[]
  | k + 1 => growAll N (iterU N k)

/-- The routes for the destination, after enough rounds to reach the fixpoint. -/
def Uarr (N : Network) : Array (Array Route) := iterU N 12

def U (N : Network) (k : Nat) : Array Route := (Uarr N).getD k #[]

end FatTree.Guarded.K20.Trial
