import experiments.fattree.runs.trial.Generic

/-!
# The routes a router may hold for `dst`

A candidate for `U`: from empty lists, add what each router's base routes, origination and
sessions give for `dst` from the routes added in the round before, until no router gains a
route. Nothing here is trusted: `blockRouterCheck` checks the result.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

def genAttr (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- The new routes of router `r` (index `i`) from the routes `D` added in the last round. -/
def stepD (N : Network) (U D : Array (Array Route)) (first : Bool) (i : Nat) (r : Router) :
    Array Route := Id.run do
  let mine := U.getD i #[]
  let dm := D.getD i #[]
  let mut acc : Array Route := #[]
  let add (acc : Array Route) (y : Route) : Array Route :=
    if blk y.network && !mine.contains y && !acc.contains y then acc.push y else acc
  let addO (acc : Array Route) (e : EvalM (Option Route)) : Array Route :=
    match e with | .ok (some y) => add acc y | _ => acc
  if first then
    for b in r.base do acc := add acc b
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in dm do
          if blk x.network then acc := addO acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := N.routers[l.sender]? then
      let s := l.session.reverse
      for x in D.getD l.sender #[] do
        if blk x.network then
          match Bgp.exportRoute k.config s x with
          | .ok (some y) => acc := addO acc (Bgp.importRoute r.config l.session y)
          | _ => pure ()
          if !x.isBgpRoute then
            match Bgp.exportMainRibRoute k.config s x (genAttr k) with
            | .ok (some y) => acc := addO acc (Bgp.importRoute r.config l.session y)
            | _ => pure ()
  return acc

def iterD (N : Network) : Nat → Bool → Array (Array Route) → Array (Array Route) →
    Array (Array Route)
  | 0, _, U, _ => U
  | n + 1, first, U, D =>
    let D' := N.routers.mapIdx fun i r => stepD N U D first i r
    if D'.all (·.isEmpty) && !first then U
    else iterD N n false (U.mapIdx fun i u => u ++ D'.getD i #[]) D'

/-- The routes each router may hold for `dst`, by index. -/
def routeUniverse (N : Network) (rounds : Nat) : Array (Array Route) :=
  iterD N rounds true (Array.replicate N.size #[]) (Array.replicate N.size #[])

end FatTree.Trial
