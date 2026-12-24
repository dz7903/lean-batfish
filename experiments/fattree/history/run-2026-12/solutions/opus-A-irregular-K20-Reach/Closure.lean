import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# The routes for the destination each router can ever hold

`closure N` over-approximates, for each router, the routes for `dst` it may hold at any time:
the least family closed under what `Network.blockRouterCheck` asks for.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model FatTree

/-- The block: the destination alone. -/
def blk (p : Prefix) : Bool := p == dst

/-- The route a step produces, if it is in the block. -/
def outOpt : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then #[y] else #[]
  | _ => #[]

/-- What router `k` sends over `s` of `x`, imported by configuration `c` over `s'`. -/
def sendOut (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session) (x : Route) :
    Array Route :=
  let imp : EvalM (Option Route) → Array Route := fun e => match e with
    | .ok (some y) => outOpt (Bgp.importRoute c s' y)
    | _ => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

/-- The routes in the block router `r` may get from the family `U`. -/
def newRoutes (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let own := (U.getD r.index #[]).filter (blk ·.network)
  let base := r.base.filter (blk ·.network)
  let redist := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => own.foldl (init := acc) fun acc x =>
            acc ++ outOpt (Bgp.redistribute r.config p pol mech x)
        | none => acc
    | none => #[]
  let recv := r.bgpLinks.foldl (init := #[]) fun acc l =>
    match N.routers[l.sender]? with
    | some k => ((U.getD l.sender #[]).filter (blk ·.network)).foldl (init := acc) fun acc x =>
        acc ++ sendOut k l.session.reverse r.config l.session x
    | none => acc
  base ++ redist ++ recv

/-- Add routes that are not there yet. -/
def addNew (old new : Array Route) : Array Route :=
  new.foldl (init := old) fun acc y => if acc.contains y then acc else acc.push y

/-- One round. -/
def round (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r => addNew (U.getD r.index #[]) (newRoutes N U r)

/-- Rounds until nothing changes. -/
def closureGo (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | fuel + 1, U => let V := round N U; if V == U then U else closureGo N fuel V

def closure (N : Network) : Array (Array Route) :=
  closureGo N 50 (Array.replicate N.size #[])

end Trial
