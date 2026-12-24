import experiments.fattree.runs.trial.Data

/-!
# The CB-graph's roots and edges, and the checks the proof needs, computed on a network

Everything takes the network `N` and the lists `UA` of the routes each router may hold for
the destination (`Uarr N`), so that the proof is stated for any network that passes the
checks, and evaluation computes `UA` once.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The router of `edge0_0`, which originates the destination. -/
def origin : Nat := 300

/-- Nothing comes from outside. -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- The routes router `k` may hold for the destination. -/
def UofA (UA : Array (Array Route)) (k : Nat) : Array Route := UA.getD k #[]

/-- The router's BGP sessions' remote addresses are covered by connected routes of its own. -/
def connB (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.base.any fun c =>
    !c.nonRouting && c.network == Prefix.make l.session.remoteIp c.network.len

/-- What every router passes. -/
def routerB (N : Network) (UA : Array (Array Route)) (i : Nat) (r : Router) : Bool :=
  r.index == i && N.blockRouterCheck block (UofA UA) menu0 r && fwdRouterB r && connB r &&
  r.bgp.isSome

/-- A route exported and then imported over a session gives no route. -/
def noImp (c : Configuration) (s : Bgp.Session) : EvalM (Option Route) → Bool
  | .ok (some y) => noRoute (Bgp.importRoute c s y)
  | _ => true

/-- What `edge0_0` passes: it has a connected route for the destination, which redistributed
gives a route; what it may hold for the destination that is non-routing is its own route; it
imports nothing for the destination; it has no announcements. -/
def originB (N : Network) (UA : Array (Array Route)) (r : Router) : Bool :=
  r.base.any (fun c => c.network == FatTree.dst && !c.nonRouting) &&
  r.config.exportBgpFromBgpRib && r.announcements.isEmpty &&
  (match r.bgp with
    | some p =>
      (UofA UA origin).all fun x => !block x.network ||
        (!x.nonRouting || x.bgp.map (·.receivedFrom) == some .self) &&
        (x.nonRouting ||
          (bgpOrigination r.config p).any fun (name, mech) =>
            match name.bind r.config.routingPolicies.find? with
            | some pol => match Bgp.redistribute r.config p pol mech x with
              | .ok (some _) => true
              | _ => false
            | none => false)
    | none => false) &&
  r.bgpLinks.all fun l => match N.routers[l.sender]? with
    | some k =>
      !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
      (UofA UA l.sender).all fun x => !block x.network ||
        noImp r.config l.session (Bgp.exportRoute k.config l.session.reverse x) &&
        (x.isBgpRoute || noImp r.config l.session
          (Bgp.exportMainRibRoute k.config l.session.reverse x (genAttr k)))
    | none => false

/-- What the other routers pass: they hold only routing routes for the destination, no base
route for it, and no multipath. -/
def otherB (UA : Array (Array Route)) (r : Router) : Bool :=
  (UofA UA r.index).all (fun x => !block x.network || !x.nonRouting) &&
  r.base.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false)

/-- A CB-edge over the session `l` of router `v` from router `u`: everything `u` may select
for the destination (at `edge0_0`, its own non-routing route), exported to `v` and imported by
`v`, gives a route with next hop the session's remote address. -/
def linkB (UA : Array (Array Route)) (u v : Router) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths &&
  (UofA UA l.sender).all fun x => !block x.network || (l.sender == origin && !x.nonRouting) ||
    match Bgp.exportRoute u.config l.session.reverse x with
    | .ok (some y) => match Bgp.importRoute v.config l.session y with
      | .ok (some z) => z.nextHop == .ip l.session.remoteIp
      | _ => false
    | _ => false

/-! ## The CB-graph -/

/-- The converged predicates of a router: its sessions' next hops resolve (`conn`), it has a
routing route for the destination in its main RIB (`base`, at `edge0_0`), it selects a route
for the destination that it sends on (`sel`). -/
inductive Idx
  | conn
  | base
  | sel
  deriving DecidableEq, Repr, Hashable, Inhabited

def roots (N : Network) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    if h : origin < N.size then
      [{ router := ⟨origin, h⟩, concl := .base },
       { router := ⟨origin, h⟩, own := [.base], concl := .sel }]
    else []

def edgesOf (N : Network) (UA : Array (Array Route)) (v : Fin N.size) : List (Edge N.size Idx) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if v.val != origin && l.sender != v.val && linkB UA N.routers[l.sender] N.routers[v] l then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none
    else none

def edges (N : Network) (UA : Array (Array Route)) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap (edgesOf N UA)

def targets (N : Network) : List (Fin N.size × Idx) := (List.finRange N.size).map (·, .sel)

/-- The chains, found by search (not trusted) and checked. -/
def chainsB (N : Network) (R : List (Root N.size Idx)) (E : List (Edge N.size Idx)) : Bool :=
  let S := Search.make R E
  (targets N).all fun f => chainsOk R E 0 f.1 f.2 (S.findChains 1 f.1 f.2)

/-- All the checks. -/
def allB (N : Network) (UA : Array (Array Route)) : Bool :=
  N.stepCheck &&
  (List.finRange N.size).all (fun v => routerB N UA v.val N.routers[v]) &&
  (if h : origin < N.size then originB N UA N.routers[origin] else false) &&
  (List.finRange N.size).all (fun v => v.val == origin || otherB UA N.routers[v]) &&
  chainsB N (roots N) (edges N UA)

end FatTree.Guarded.K20.Trial
