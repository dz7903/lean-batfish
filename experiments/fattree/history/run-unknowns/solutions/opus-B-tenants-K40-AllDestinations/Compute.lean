import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Computing, for one block of networks, which routes each router may hold

`closeU` computes per-router route sets closed under what `Network.blockRouterCheck` asks:
base routes in the block, redistribution, and import of what neighbors export.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- Push the routes of `ys` not already in `xs`. -/
def addAll (xs ys : Array Route) : Array Route :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc.push y) xs

/-- What `r` gets in the block from what it has (`own`) and from what its neighbors have. -/
def gain (N : Network) (block : Prefix → Bool) (U : Array (Array Route)) (r : Router) :
    Array Route := Id.run do
  let own := U[r.index]!
  let mut out : Array Route := #[]
  let take (e : EvalM (Option Route)) (out : Array Route) : Array Route :=
    match e with
    | .ok (some y) => if block y.network then out.push y else out
    | _ => out
  for y in r.base do
    if block y.network then out := out.push y
  match r.bgp with
  | some p =>
    for (name, mech) in bgpOrigination r.config p do
      match name.bind r.config.routingPolicies.find? with
      | some pol =>
        for x in own do
          if block x.network then out := take (Bgp.redistribute r.config p pol mech x) out
      | none => pure ()
  | none => pure ()
  for l in r.bgpLinks do
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      for x in U[l.sender]! do
        if block x.network then
          match Bgp.exportRoute k.config s x with
          | .ok (some y) => out := take (Bgp.importRoute r.config l.session y) out
          | _ => pure ()
          if !x.isBgpRoute then
            match Bgp.exportMainRibRoute k.config s x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) with
            | .ok (some y) => out := take (Bgp.importRoute r.config l.session y) out
            | _ => pure ()
    | none => pure ()
  return out

/-- Iterate `gain` until nothing changes (at most `fuel` rounds). -/
def closeU (N : Network) (block : Prefix → Bool) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | fuel + 1, U =>
    let U' := N.routers.map fun r => addAll U[r.index]! (gain N block U r)
    if U'.map (·.size) == U.map (·.size) then U else closeU N block fuel U'

def blockOf (d : Prefix) : Prefix → Bool := fun q => q == d

def routesFor (N : Network) (d : Prefix) : Array (Array Route) :=
  closeU N (blockOf d) 20 (N.routers.map fun _ => #[])

end FatTree.Trial
