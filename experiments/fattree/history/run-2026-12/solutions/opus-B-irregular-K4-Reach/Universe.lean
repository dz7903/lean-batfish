import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# The routes each router can ever hold for a block of networks

Two blocks: the destination alone (`blkA`), and the prefixes of the links (`blkB`, the
networks of length 31). For a block, `iter blk n` iterates from nothing a closure of what an
update does with routes of the block (the moves `Network.blockRouterCheck` checks): base
routes, redistribution, and export then import over each session. `UA` and `UB` are the
fixpoints; `blockRouterCheck` then checks, by computation, that they are closed.
-/

namespace FatTree.Irregular.K4.Proof

open LeanBatfish LeanBatfish.Model FatTree

/-- The block of the destination alone. -/
def blkA (p : Prefix) : Bool := p == dst

/-- The block of the prefixes of the links. -/
def blkB (p : Prefix) : Bool := p.len.val == 31

/-- Add `y` to `acc` if it is a new route of the block. -/
def addR (blk : Prefix → Bool) (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network && !acc.contains y then acc.push y else acc
  | _ => acc

/-- One round of the closure at router `r`, given the current lists `U`. -/
def grow1 (blk : Prefix → Bool) (U : Nat → Array Route) (r : Router) : Array Route := Id.run do
  let mut acc := U r.index
  for y in r.base do
    if blk y.network && !acc.contains y then acc := acc.push y
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in U r.index do
          if blk x.network then acc := addR blk acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := network.routers[l.sender]? then
      for x in U l.sender do
        if blk x.network then
          match Bgp.exportRoute k.config l.session.reverse x with
          | .ok (some y) => acc := addR blk acc (Bgp.importRoute r.config l.session y)
          | _ => pure ()
          if !x.isBgpRoute then
            match Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) with
            | .ok (some y) => acc := addR blk acc (Bgp.importRoute r.config l.session y)
            | _ => pure ()
  return acc

def growAll (blk : Prefix → Bool) (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.map fun r => grow1 blk (fun k => U.getD k #[]) r

def iter (blk : Prefix → Bool) : Nat → Array (Array Route)
  | 0 => Array.replicate network.size #[]
  | n + 1 => growAll blk (iter blk n)

/-- The routes for the destination router `k` may hold. -/
def UA (k : Nat) : Array Route := (iter blkA 8).getD k #[]

/-- The routes for the links router `k` may hold. -/
def UB (k : Nat) : Array Route := (iter blkB 8).getD k #[]

end FatTree.Irregular.K4.Proof
