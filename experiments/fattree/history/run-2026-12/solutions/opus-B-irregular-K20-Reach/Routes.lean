import LeanBatfishLib
import experiments.fattree.runs.trial.Theory

/-!
# The routes each router may hold for the destination

`computeRoutes N` over-approximates, for each router, the routes for the destination it can
ever hold: its base routes, what its `network` and redistribution statements originate from
them, and what it imports of what its neighbors export of theirs, iterated to a fixed point.
Nothing here is trusted: the proof only uses that the result passes
`Network.blockRouterCheck` (`FatTree.ReachCB.checksB`).
-/

namespace FatTree.ReachCB

open LeanBatfish LeanBatfish.Model

private def addRoute (acc : Array Route) (y : Route) : Array Route :=
  if acc.contains y then acc else acc.push y

private def addResult (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then addRoute acc y else acc
  | _ => acc

/-- One round for router `r`: what it may hold, given what every router may hold. -/
def roundRouter (N : Network) (U : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let own := U[r.index]?.getD #[]
  let mut acc := own
  for y in r.base do
    if blk y.network then acc := addRoute acc y
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in own do
          acc := addResult acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := N.routers[l.sender]? then
      let s := l.session.reverse
      for x in U[l.sender]?.getD #[] do
        if let .ok (some e) := Bgp.exportRoute k.config s x then
          acc := addResult acc (Bgp.importRoute r.config l.session e)
        if !x.isBgpRoute then
          if let .ok (some e) := Bgp.exportMainRibRoute k.config s x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) then
            acc := addResult acc (Bgp.importRoute r.config l.session e)
  return acc

/-- Rounds until nothing changes (at most `fuel`). -/
def iterateRoutes (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | fuel + 1, U =>
    let U' := N.routers.map (roundRouter N U)
    if U'.map (·.size) == U.map (·.size) then U else iterateRoutes N fuel U'

def computeRoutes (N : Network) : Array (Array Route) :=
  iterateRoutes N 20 (N.routers.map fun _ => #[])

end FatTree.ReachCB
