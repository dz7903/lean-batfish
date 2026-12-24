import experiments.fattree.runs.trial.Checks

/-!
# The routes a router may hold for the destination

A fixpoint over the network: a router's base routes for the destination, what it
redistributes of them, and what it imports of what its BGP neighbours export of theirs. Only
used as data: `Checks.allChecks` verifies that the result is closed under the updates.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model

def attrPol (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

def addU (acc : Array Route) (y : Route) : Array Route :=
  if blk y.network then (if acc.contains y then acc else acc.push y) else acc

def addOpt (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => addU acc y
  | _ => acc

def growOne (N : Network) (U : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut acc := U[r.index]!
  for b in r.base do
    acc := addU acc b
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in U[r.index]! do
          acc := addOpt acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := N.routers[l.sender]? then
      for x in U[l.sender]! do
        let imp : EvalM (Option Route) → Array Route → Array Route := fun e acc => match e with
          | .ok (some y) => addOpt acc (Bgp.importRoute r.config l.session y)
          | _ => acc
        acc := imp (Bgp.exportRoute k.config l.session.reverse x) acc
        if !x.isBgpRoute then
          acc := imp (Bgp.exportMainRibRoute k.config l.session.reverse x (attrPol k)) acc
  return acc

def fixU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U =>
    let U' := N.routers.map (growOne N U)
    if U'.map (·.size) == U.map (·.size) then U else fixU N n U'

def routesOf (N : Network) : Array (Array Route) := fixU N 30 (N.routers.map fun _ => #[])

end FatTreeTrial
