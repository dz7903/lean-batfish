import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOrigin
import LeanBatfishLib

/-!
# Computed data for the proof of `FatTree.Open.K4.reach`

The block is the destination prefix `dst`. `U i` over-approximates the routes for `dst` that
router `i` may hold, computed as a fixpoint of what routers originate, redistribute, send
and import.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model FatTree

/-- The block: the destination prefix. -/
def blk (p : Prefix) : Bool := p == dst

def optToArray : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addAll (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

/-- What router `i` may hold in the block, given what all routers may hold (`U`). -/
def grow (N : Network) (U : Array (Array Route)) (i : Nat) : Array Route := Id.run do
  let some r := N.routers[i]? | return #[]
  let Ui := U.getD i #[]
  let mut acc := addAll Ui (r.base.filter (blk ·.network))
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in Ui do
          acc := addAll acc (optToArray (Bgp.redistribute r.config p pol mech x))
  for l in r.bgpLinks do
    let some k := N.routers[l.sender]? | continue
    let s := l.session.reverse
    for x in U.getD l.sender #[] do
      if !blk x.network then continue
      let imp (e : EvalM (Option Route)) : Array Route := match e with
        | .ok (some y) => optToArray (Bgp.importRoute r.config l.session y)
        | _ => #[]
      acc := addAll acc (imp (Bgp.exportRoute k.config s x))
      if !x.isBgpRoute then
        acc := addAll acc (imp (Bgp.exportMainRibRoute k.config s x fun g =>
          (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
            gr.attributePolicy.bind k.config.routingPolicies.find?))
  return acc

def growAll (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  (Array.range N.size).map (grow N U)

def fix (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => fix N n (growAll N U)

def Utab : Array (Array Route) := fix network 30 (Array.replicate network.size #[])

def U (i : Nat) : Array Route := Utab.getD i #[]

def menu (_ : Nat) (_ : Ip) : Array Route := #[]

end FatTree.Open.K4.Proof
