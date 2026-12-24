import experiments.fattree.runs.trial.Graph

/-!
# The routes for `dst` each router may hold

`closure N` computes, by iteration, lists `U k` closed under what the block check
(`Network.blockRouterCheck`) asks: the router's own routes for `dst`, what it originates from
them, and what it imports of what its neighbors send of theirs. Nothing here is trusted: the
checks of `Graph.lean` are run on the result.
-/

namespace FatTree.RFProof

open LeanBatfish LeanBatfish.Model

def addR (acc : Array Route) (y : Route) : Array Route := if acc.contains y then acc else acc.push y

def addOpt (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then addR acc y else acc
  | _ => acc

def closureStep (N : Network) (U : Array (Array Route)) : Array (Array Route) := Id.run do
  let mut out := U
  for r in N.routers do
    let i := r.index
    let mut acc := U[i]!
    for b in r.base do
      if blk b.network then acc := addR acc b
    match r.bgp with
    | some p =>
      for (name, mech) in bgpOrigination r.config p do
        match name.bind r.config.routingPolicies.find? with
        | some pol => for x in U[i]! do
            if blk x.network then acc := addOpt acc (Bgp.redistribute r.config p pol mech x)
        | none => pure ()
    | none => pure ()
    for l in r.bgpLinks do
      match N.routers[l.sender]? with
      | some k =>
        let s := l.session.reverse
        for x in U[l.sender]! do
          if blk x.network then
            match Bgp.exportRoute k.config s x with
            | .ok (some y) => acc := addOpt acc (Bgp.importRoute r.config l.session y)
            | _ => pure ()
            if !x.isBgpRoute then
              match Bgp.exportMainRibRoute k.config s x (fun g =>
                (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                  gr.attributePolicy.bind k.config.routingPolicies.find?) with
              | .ok (some y) => acc := addOpt acc (Bgp.importRoute r.config l.session y)
              | _ => pure ()
      | none => pure ()
    out := out.set! i acc
  return out

def closureIter (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U =>
    let U' := closureStep N U
    if U'.map (·.size) == U.map (·.size) then U else closureIter N n U'

def closure (N : Network) : Array (Array Route) :=
  closureIter N 50 (Array.replicate N.size #[])

end FatTree.RFProof
