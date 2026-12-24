import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib
import experiments.fattree.runs.trial.Reject
import experiments.fattree.runs.trial.Steps

/-!
# The data of the proof, computed from the network

* `theU`: for each router, the routes for the destination it may ever hold (its *menu* of the
  block `{dst}`), computed as a closure over the sessions. Whether it is closed is checked
  separately (`Network.blockRouterCheck`), so the closure computation is not trusted.
* `parent`: the CB-edge that brings each router its route: an aggregation router of pod 0
  learns from `edge0_0`, a core from the aggregation router of pod 0 it is linked to, an
  aggregation router of another pod from a core, and an edge router from the first
  aggregation router of its pod.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def addR (a : Array Route) (y : Route) : Array Route := if a.contains y then a else a.push y

/-- One round of the closure: what each router may get from its own routes and its neighbors'. -/
def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r => Id.run do
    let mut acc := U.getD r.index #[]
    if let some p := r.bgp then
      for (name, mech) in bgpOrigination r.config p do
        if let some pol := name.bind r.config.routingPolicies.find? then
          for x in U.getD r.index #[] do
            if blk x.network then
              if let .ok (some y) := Bgp.redistribute r.config p pol mech x then acc := addR acc y
    for l in r.bgpLinks do
      let some k := N.routers[l.sender]? | continue
      let s := l.session.reverse
      for x in U.getD l.sender #[] do
        if !blk x.network then continue
        if let .ok (some y) := Bgp.exportRoute k.config s x then
          if let .ok (some z) := Bgp.importRoute r.config l.session y then acc := addR acc z
        if !x.isBgpRoute then
          if let .ok (some y) := Bgp.exportMainRibRoute k.config s x (genPol k) then
            if let .ok (some z) := Bgp.importRoute r.config l.session y then acc := addR acc z
    return acc

def initU (N : Network) : Array (Array Route) := N.routers.map fun r => r.base.filter (blk ·.network)

def closeU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => let V := stepU N U; if V.map (·.size) == U.map (·.size) then U else closeU N n V

/-- Decides `UpThenDown`: some split point leaves a climbing prefix and a descending suffix. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

/-- Decides `ValleyFree`. -/
def valleyFreeB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upThenDownB l
  | none => false

/-! ## The CB-graph, for any network `M` with menus `U` -/

/-- The converged predicates of a router: `conn`, its main RIB holds its base routes; `dst`, it
has a best path for the destination. -/
inductive Idx
  | conn
  | dst
  deriving DecidableEq, Repr

/-- The index of `edge0_0`. -/
def e00 : Nat := 300

/-- The router whose route a router waits for, by hostname. -/
def parentName (h : String) : Option String :=
  if h.startsWith "aggr0_" then some "edge0_0"
  else if h.startsWith "core" then
    (String.ofList (h.toList.drop 4)).toNat?.map fun c => s!"aggr0_{c / 10}"
  else if h.startsWith "aggr" then
    match (String.ofList (h.toList.drop 4)).splitOn "_" with
    | [_, i] => i.toNat?.map fun i => s!"core{10 * i}"
    | _ => none
  else if h.startsWith "edge" then
    if h == "edge0_0" then none else
    match (String.ofList (h.toList.drop 4)).splitOn "_" with
    | [p, _] => some s!"aggr{p}_0"
    | _ => none
  else none

section
variable (M : Network) (U : Nat → Array Route)

def parent (v : Fin M.size) : Option (Fin M.size) :=
  (parentName (FatTree.hostOf M v)).bind (M.find? ·)

open LeanBatfish.Theory.IndexedCBGraph in
def roots : List (Root M.size Idx) :=
  ((List.finRange M.size).map fun v => { router := v, concl := .conn }) ++
    ((List.finRange M.size).filter (·.val == e00)).map fun v =>
      { router := v, own := [.conn], concl := .dst }

open LeanBatfish.Theory.IndexedCBGraph in
def edges : List (Edge M.size Idx) :=
  (List.finRange M.size).filterMap fun v => (parent M v).map fun u =>
    { src := u, prem := .dst, dst := v, own := [.conn],
      concl := .dst }

/-- A route no route beats in the main RIB. -/
def keyMin (b : Route) : Bool := b.admin == 0 && b.metric == 0 && !b.nonRouting

/-- `ip` resolves in a main RIB that holds the router's base routes. -/
def resolvB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => keyMin b && !b.nonForwarding && b.network == Prefix.make ip b.network.len

/-- The routes of `us` in the block are routing and have the same main-RIB preference. -/
def sameKeyB (us : Array Route) : Bool :=
  match us.find? (blk ·.network) with
  | none => true
  | some y0 => us.all fun y =>
    !blk y.network || (!y.nonRouting && Rib.mainPreference y == Rib.mainPreference y0)

/-- What is exported, imported over `l`, is a route for the destination via the session's peer. -/
def passB (rv : Router) (l : BgpLink) (e? : EvalM (Option Route)) : Bool :=
  match e? with
  | .ok (some e) =>
    match Bgp.importRoute rv.config l.session e with
    | .ok (some z) => z.network == FatTree.dst && z.nextHop == .ip l.session.remoteIp
    | _ => false
  | _ => false

/-- The route was originated by the router itself. -/
def selfB (x : Route) : Bool := x.bgp.map (·.receivedFrom) == some .self

/-- The CB-edge from `u` to `v`: whatever best path for the destination `u` may hold, `v`
receives it, imports it with a next hop it resolves, and selects a route that is active. -/
def edgeB (u v : Fin M.size) : Bool :=
  match (M.routers[v]).bgpLinks.find? (·.sender == u.val), (M.routers[v]).bgp with
  | some l, some p =>
    v.val != e00 && (M.routers[u]).bgp.isSome && !(Bgp.ribSettings p).multipath &&
    !l.session.reverse.additionalPaths &&
    resolvB (M.routers[v]) l.session.remoteIp && (M.routers[v]).base.all (!blk ·.network) &&
    sameKeyB (U v) &&
    (U u).all fun x => !blk x.network ||
      (u.val != e00 &&
        passB (M.routers[v]) l (Bgp.exportRoute (M.routers[u]).config l.session.reverse x)) ||
      (u.val == e00 && ((!x.nonRouting && x.admin < 1) ||
        (selfB x && (M.routers[u]).config.exportBgpFromBgpRib &&
          passB (M.routers[v]) l (Bgp.exportRoute (M.routers[u]).config l.session.reverse x))))
  | _, _ => false

/-- The router originates the destination from a base route, and its candidates that are
routing routes have distance at least 1. -/
def originB (v : Fin M.size) : Bool :=
  match (M.routers[v]).bgp with
  | some p =>
    (M.routers[v]).config.keepsAdmin && (M.routers[v]).announcements.isEmpty &&
    p.aggregates.isEmpty &&
    (M.routers[v]).externalPeers.all (fun e =>
      1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
    (M.routers[v]).bgpLinks.all (fun l =>
      1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
    match p.redistributionPolicy.bind (M.routers[v]).config.routingPolicies.find? with
    | some pol => (M.routers[v]).base.any fun b => keyMin b &&
        match Bgp.redistribute (M.routers[v]).config p pol .redistribute b with
        | .ok (some y) => y.network == FatTree.dst
        | _ => false
    | none => false
  | none => false

def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

def globalB : Bool :=
  M.stepCheck && (List.finRange M.size).all (fun i => (M.routers[i]).index == i.val) &&
  M.routers.all (M.blockRouterCheck blk U menu0) &&
  M.routers.all (fun r => r.externalPeers.all fun e => importRejects r.config e.2 FatTree.dst)

def vfAllB : Bool :=
  (List.finRange M.size).all fun i => (U i).all fun x => !blk x.network || valleyFreeB M i x

def edgesB : Bool :=
  (edges M).all fun e => e.src != e.dst && e.prem == .dst && edgeB M U e.src e.dst

def rootsB : Bool :=
  (roots M).all fun r => r.concl == .conn || (r.router.val == e00 && originB M r.router)

def targets : List (Fin M.size × Idx) := (List.finRange M.size).map (·, .dst)

def connB : Bool :=
  let cl := LeanBatfish.Theory.IndexedCBGraph.closure (roots M) (edges M) 8
  (targets M).all fun t => decide (t ∈ cl)

end

/-! ## The fat tree with 20 pods, policy `open` -/

abbrev N : Network := FatTree.Open.K20.network

/-- The menus. -/
def theU : Array (Array Route) := closeU N 30 (initU N)

def U (i : Nat) : Array Route := theU.getD i #[]

end FatTree.Trial
