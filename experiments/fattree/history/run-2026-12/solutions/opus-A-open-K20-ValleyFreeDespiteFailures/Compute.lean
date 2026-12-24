import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# What the routers of the fat tree can hold for the destination

A finite over-approximation, computed: `Ucomp[i]` lists every route router `i` may hold for the
destination (`FatTree.dst`), in any table, at any time. It is the least set closed under
origination and under sending over sessions (export by the sender, import by the receiver);
`Checks.lean` checks that it is closed (`Network.blockRouterCheck`).
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model

abbrev N := FatTree.Open.K20.network

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def addR (acc : Array Route) (o : EvalM (Option Route)) : Array Route :=
  match o with
  | .ok (some y) => if blk y.network && !acc.contains y then acc.push y else acc
  | _ => acc

def genFn (k : Router) := fun (g : Route) =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `r` gets from the routes `fresh` (by router), added to `acc`. -/
def gain (U fresh : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut acc := U[r.index]!
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in fresh[r.index]! do
          if blk x.network then acc := addR acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    let some k := N.routers[l.sender]? | continue
    let s := l.session.reverse
    for x in fresh[l.sender]! do
      if !blk x.network then continue
      match Bgp.exportRoute k.config s x with
      | .ok (some y) => acc := addR acc (Bgp.importRoute r.config l.session y)
      | _ => pure ()
      if !x.isBgpRoute then
        match Bgp.exportMainRibRoute k.config s x (genFn k) with
        | .ok (some y) => acc := addR acc (Bgp.importRoute r.config l.session y)
        | _ => pure ()
  return acc

def iterU : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | n + 1, U, fresh =>
    let U' := N.routers.map (gain U fresh)
    let fresh' := (U'.zip U).map fun (a, b) => a.extract b.size a.size
    if fresh'.all (·.isEmpty) then U' else iterU n U' fresh'

def U0 : Array (Array Route) := N.routers.map fun r => r.base.filter (blk ·.network)

/-- The routes each router may hold for the destination. -/
def Ucomp : Array (Array Route) := iterU 30 U0 U0

end FatTree.Open.K20.Trial
