import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.runs.trial.Graph

/-!
# The data of the proof for the fat tree with 20 pods

The routes for the destination each router can ever hold (`Uarr`), computed as a fixpoint of
what routers originate and import from what their neighbors export; the next hops they
resolve and the connected routes the origin redistributes.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model FatTree

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- What router `r` may newly hold in the block, from the routes `New` added in the last
round (semi-naive iteration). -/
def grow (N : Network) (New : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mine := New.getD r.index #[]
  let mut acc := #[]
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in mine do
          if blk x.network then
            acc := acc ++ optRoute (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := N.routers[l.sender]? then
      let s := l.session.reverse
      for x in New.getD l.sender #[] do
        if blk x.network then
          if let .ok (some e) := Bgp.exportRoute k.config s x then
            acc := acc ++ optRoute (Bgp.importRoute r.config l.session e)
          if !x.isBgpRoute then
            if let .ok (some e) := Bgp.exportMainRibRoute k.config s x (fun g =>
                (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                  gr.attributePolicy.bind k.config.routingPolicies.find?) then
              acc := acc ++ optRoute (Bgp.importRoute r.config l.session e)
  return dedup acc

/-- Rounds of `grow` until no router learns a new route (at most `fuel`). -/
def fix (N : Network) (U New : Array (Array Route)) : Nat → Array (Array Route)
  | 0 => U
  | fuel + 1 =>
    if New.all (·.isEmpty) then U else
    let cands := N.routers.map (grow N New)
    let New' := cands.mapIdx fun i c => c.filter fun y => !(U.getD i #[]).contains y
    let U' := U.mapIdx fun i u => u ++ New'.getD i #[]
    fix N U' New' fuel

def baseArr : Array (Array Route) := network.routers.map fun r => r.base.filter (blk ·.network)

def Uarr : Array (Array Route) := fix network baseArr baseArr 20
def nextHops (rs : Array Route) : Array Ip :=
  rs.foldl (init := #[]) fun acc r =>
    match r.nextHop with
    | .ip nh => if acc.contains nh then acc else acc.push nh
    | _ => acc

def NHarr : Array (Array Ip) := Uarr.map nextHops

def data : Data where
  U k := Uarr.getD k #[]
  NH k := NHarr.getD k #[]
  C k := (network.routers.getD k default).base.filter (blk ·.network)

end FatTree.Guarded.K20.Trial
