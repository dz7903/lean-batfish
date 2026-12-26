import experiments.fattree.runs.trial.StepOkX
import experiments.fattree.spec.Spec

/-!
# What is computed for one destination

For a destination `d`, the block of the networks equal to `d`:

* `routesFor N d`: for each router, a finite list of routes for `d` closed under what the
  router can make of the lists of its neighbors (`blockRouterCheck` verifies the closure);
* `treeFor N d U`: a spanning tree of the routers that get a route for `d`: each router's
  parent link, and a rank that decreases towards the origin;
* `destCheck N d`: all the checks the proof needs, as one boolean.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The block of the prefix `d`. -/
def blockOf (d : Prefix) : Prefix → Bool := fun q => q == d

/-- No external menus: the routers receive nothing from outside. -/
def noMenu : Nat → Ip → Array Route := fun _ _ => #[]

def optRoute : EvalM (Option Route) → Option Route
  | .ok (some r) => some r
  | _ => none

def addNew (acc : Array Route) (r : Route) : Array Route := if acc.contains r then acc else acc.push r

def addOpt (acc : Array Route) : Option Route → Array Route
  | some r => addNew acc r
  | none => acc

def mainAttr (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `r` (index `i`) makes of the routes `src` of the routers: redistribution of its
own, and imports of what its neighbors export. -/
def produce (N : Network) (d : Prefix) (src : Array (Array Route)) (i : Nat) (r : Router) :
    Array Route := Id.run do
  let mut acc := #[]
  match r.bgp with
  | some p =>
    for (name, mech) in bgpOrigination r.config p do
      match name.bind r.config.routingPolicies.find? with
      | some pol =>
        for x in src.getD i #[] do
          if x.network == d then
            acc := addOpt acc (optRoute (Bgp.redistribute r.config p pol mech x))
      | none => pure ()
  | none => pure ()
  for l in r.bgpLinks do
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      for x in src.getD l.sender #[] do
        if x.network == d then
          match optRoute (Bgp.exportRoute k.config s x) with
          | some e => acc := addOpt acc (optRoute (Bgp.importRoute r.config l.session e))
          | none => pure ()
          if !x.isBgpRoute then
            match optRoute (Bgp.exportMainRibRoute k.config s x (mainAttr k)) with
            | some e => acc := addOpt acc (optRoute (Bgp.importRoute r.config l.session e))
            | none => pure ()
    | none => pure ()
  return acc

def totalSize (U : Array (Array Route)) : Nat := U.foldl (fun n a => n + a.size) 0

/-- Semi-naive closure: `new` holds the routes added in the last round. -/
def closeRoutes (N : Network) (d : Prefix) :
    Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | fuel + 1, U, new =>
    if totalSize new == 0 then U else
    let new' := N.routers.mapIdx fun i r =>
      let old := U.getD i #[]
      (produce N d new i r).foldl (fun acc z => if old.contains z || acc.contains z then acc else acc.push z) #[]
    let U' := U.mapIdx fun i a => a ++ new'.getD i #[]
    closeRoutes N d fuel U' new'

/-- The routes for `d` each router may hold. -/
def routesFor (N : Network) (d : Prefix) : Array (Array Route) :=
  let U0 := N.routers.map fun r => r.base.filter (·.network == d)
  closeRoutes N d 40 U0 U0
/-! ## Liveness checks -/

/-- A base route of the router that is always in its main RIB and covers `nh`. -/
def coverOk (c : Route) (nh : Ip) : Bool :=
  !c.nonRouting && !c.nonForwarding && c.admin == 0 && c.metric == 0 &&
    c.network == Prefix.make nh c.network.len

def baseCovers (r : Router) (nh : Ip) : Bool := r.base.any fun c => coverOk c nh

/-- The next hop of an imported route resolves once the router's main RIB has its base routes. -/
def resolvesOk (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || baseCovers r nh
  | _ => true

/-- Every route for `d` that `k` may select gets to `r` over link `l`. -/
def linkOk (N : Network) (d : Prefix) (U : Array (Array Route)) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k =>
    k.bgp.isSome && !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    (U.getD l.sender #[]).all fun x => x.network != d || (!x.nonRouting && x.admin == 0) ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) =>
        match Bgp.importRoute r.config l.session e with
        | .ok (some z) => resolvesOk r z
        | _ => false
      | _ => false
  | none => false

/-- The router originates a route for `d` from a base route always in its main RIB. -/
def originOk (d : Prefix) (r : Router) : Bool :=
  match r.bgp with
  | some p =>
    r.base.any fun c => c.network == d && !c.nonRouting && c.admin == 0 && c.metric == 0 &&
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech c with
          | .ok (some _) => true
          | _ => false
        | none => false
  | none => false

/-- The spanning tree: for each router, the rank (0 at origins) and the parent link. -/
structure Tree where
  rank : Array (Option Nat)
  parent : Array Nat

def treeRound (N : Network) (d : Prefix) (U : Array (Array Route)) (m : Nat) (T : Tree) : Tree :=
  N.routers.foldl (init := (T, 0)) (fun (acc, i) r =>
    match T.rank.getD i none with
    | some _ => (acc, i + 1)
    | none =>
      match (List.range r.bgpLinks.size).find? fun li =>
          match T.rank.getD (r.bgpLinks.getD li default).sender none with
          | some rk => rk < m && linkOk N d U r (r.bgpLinks.getD li default)
          | none => false with
      | some li => ({ rank := acc.rank.set! i (some m), parent := acc.parent.set! i li }, i + 1)
      | none => (acc, i + 1)) |>.1

def treeLoop (N : Network) (d : Prefix) (U : Array (Array Route)) : Nat → Nat → Tree → Tree
  | 0, _, T => T
  | fuel + 1, m, T => treeLoop N d U fuel (m + 1) (treeRound N d U m T)

def treeFor (N : Network) (d : Prefix) (U : Array (Array Route)) : Tree :=
  let init : Tree := { rank := N.routers.map fun r => if originOk d r then some 0 else none
                       parent := Array.replicate N.size 0 }
  treeLoop N d U 12 1 init

/-- The tree's conditions at router `i`. -/
def nodeOk (N : Network) (d : Prefix) (U : Array (Array Route)) (T : Tree) (i : Nat) (r : Router) :
    Bool :=
  match T.rank.getD i none with
  | none => true
  | some 0 => originOk d r
  | some (m + 1) =>
    let li := T.parent.getD i 0
    li < r.bgpLinks.size &&
    (match T.rank.getD (r.bgpLinks.getD li default).sender none with
      | some rk => rk ≤ m
      | none => false) &&
    linkOk N d U r (r.bgpLinks.getD li default)

/-- The router is an edge router. -/
def isEdgeB (r : Router) : Bool := tier r.config.hostname == some 0

def destCheckWith (N : Network) (d : Prefix) (U : Array (Array Route)) (T : Tree) : Bool :=
  N.routers.all (N.blockRouterCheck (blockOf d) (fun k => U.getD k #[]) noMenu) &&
  (List.range N.size).all (fun i => nodeOk N d U T i (N.routers.getD i default)) &&
  (List.range N.size).all (fun i => !isEdgeB (N.routers.getD i default) || (T.rank.getD i none).isSome)

def destCheck (N : Network) (d : Prefix) : Bool :=
  let U := routesFor N d
  destCheckWith N d U (treeFor N d U)

/-- The conditions of `bgpCandidates_admin` with distance 1. -/
def routerAdminOk (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => true) &&
  r.bgpLinks.all fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)

/-- Checks about the network that do not depend on the destination. -/
def netCheck (N : Network) : Bool :=
  N.stepCheckX && (List.range N.size).all fun i => (N.routers.getD i default).index == i &&
    (N.routers.getD i default).bgp.isSome && routerAdminOk (N.routers.getD i default)

end FatTree.Trial
