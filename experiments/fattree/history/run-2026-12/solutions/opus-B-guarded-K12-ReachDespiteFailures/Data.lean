import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the CB-graph of `FatTree.Guarded.K12`

The routes for the destination that each router may hold (`UU`), computed as a closure of
what the routers originate and pass on.
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def okSome : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- The attribute policies of generated routes, as `Router.exportPairs` uses them. -/
def attrPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `r` gets over link `l` from route `x` of its sender `k`. -/
def passOn (r k : Router) (l : BgpLink) (x : Route) : Array Route :=
  (match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some y) => okSome (Bgp.importRoute r.config l.session y)
    | _ => #[]) ++
  (if x.isBgpRoute then #[] else
    match Bgp.exportMainRibRoute k.config l.session.reverse x (attrPol k) with
    | .ok (some y) => okSome (Bgp.importRoute r.config l.session y)
    | _ => #[])

def growU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let inb := cur.filter (blk ·.network)
    let base := r.base.filter (blk ·.network)
    let orig : Array Route := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => inb.flatMap fun x => okSome (Bgp.redistribute r.config p pol mech x)
          | none => #[]
      | none => #[]
    let recv := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k => ((U.getD l.sender #[]).filter (blk ·.network)).flatMap (passOn r k l)
      | none => #[]
    addNew cur (base ++ orig ++ recv)

def closeU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => let V := growU N U; if V.map (·.size) == U.map (·.size) then U else closeU N n V

/-- The routes for the destination each router may hold. -/
def U0 : Array (Array Route) := closeU network 50 (Array.replicate network.size #[])

def UU (k : Nat) : Array Route := U0.getD k #[]


/-! ## The CB-graph -/

abbrev n : Nat := network.size

/-- The converged predicates: the router's main RIB resolves the next hops of its sessions
(and holds its own routes for the destination), and the router selects a route for the
destination. -/
inductive Idx where
  | conn
  | sel
  deriving DecidableEq, Repr, Hashable

/-- The next hops a router needs to resolve. -/
def NH (v : Nat) : Array Ip := (network.routers.getD v default).bgpLinks.map (·.session.remoteIp)

/-- The router's own routes for the destination. -/
def MB (v : Nat) : Array Route := (network.routers.getD v default).base.filter (blk ·.network)

/-- The origin, `edge0_0`. -/
theorem size_eq : network.size = 180 := by native_decide

def e00 : Fin n := ⟨108, by show 108 < network.size; rw [size_eq]; decide⟩

def resolvedB (v : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => (NH v).contains nh
  | _ => true

/-- A route of the destination that a router may hold as best path, sent over link `l` of
router `v`, reaches `v` as a route for the destination whose next hop resolves. -/
def passes (v : Nat) (l : BgpLink) (r : Route) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some k =>
    match Bgp.exportRoute k.config l.session.reverse r with
    | .ok (some y) =>
      match Bgp.importRoute (network.routers.getD v default).config l.session y with
      | .ok (some z) => z.network == FatTree.dst && resolvedB v z
      | _ => false
    | _ => false

/-- The routes a best path may be: routing routes have a distance of at least 1. -/
def goodB (r : Route) : Bool := r.nonRouting || 1 ≤ r.admin

def linkOf (u v : Nat) : Option BgpLink := (network.routers.getD v default).bgpLinks.find? (·.sender == u)

def edgeOkB (u v : Nat) : Bool :=
  match linkOf u v with
  | none => false
  | some l => (UU u).all fun r => !blk r.network || !goodB r || passes v l r

open LeanBatfish.Theory IndexedCBGraph

def roots : List (Root n Idx) :=
  (List.finRange n).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := e00, own := [.conn], concl := .sel }]

def edges : List (Edge n Idx) :=
  (List.finRange n).flatMap fun (v : Fin n) =>
    ((network.routers.getD v.val default).bgpLinks.toList.filterMap fun l =>
      if h : l.sender < n then
        if l.sender ≠ v.val && edgeOkB l.sender v then
          some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
        else none
      else none)

instance : Hashable (Fin n) := ⟨fun i => hash i.val⟩

/-- The targets: the edge routers select a route. -/
def targets : List (Fin n × Idx) :=
  ((List.finRange n).filter fun i => FatTree.tier (FatTree.hostOf network i) == some 0).map (·, .sel)

def search : Search n Idx := Search.make roots edges

def cert (f : Fin n × Idx) : List Chain := search.findChains 6 f.1 f.2


/-! ## Checks, by computation -/

/-- What peers outside the network announce: nothing. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- The router's own routes resolve the next hops of its sessions, and its own route for the
destination, if any, is the only routing route of the destination it may hold. -/
def connB (v : Nat) : Bool :=
  let r := network.routers.getD v default
  (NH v).all (fun nh => r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len) &&
  (MB v).all fun b => !b.nonRouting && (UU v).all fun y => !(y.network == b.network) || y.nonRouting || y == b

def linkB (v : Nat) (l : BgpLink) : Bool :=
  decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
  l.session.reverse.advertiseInactive && !l.session.reverse.additionalPaths &&
  l.sender != v && (match network.routers[l.sender]? with
    | some k => k.bgp.isSome
    | none => false)

def routerB (v : Nat) : Bool :=
  let r := network.routers.getD v default
  r.index == v && network.blockRouterCheck blk UU menu r && fwdRouterB r &&
  r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false) &&
  r.bgpLinks.all (linkB v) && connB v

/-- `edge0_0` originates the destination from its own route. -/
def origB : Bool :=
  let r := network.routers.getD e00.val default
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => (MB e00.val).any fun x => match Bgp.redistribute r.config p pol mech x with
        | .ok (some y) => y.network == FatTree.dst
        | _ => false
      | none => false
  | none => false

def edgesB : Bool :=
  edges.all fun e => edgeOkB e.src e.dst && e.src.val != e.dst.val && e.prem == .sel &&
    e.concl == .sel && e.own == [.conn]

def chainsB : Bool :=
  targets.all fun f => chainsOk roots edges 5 f.1 f.2 (cert f)

end FatTree.Guarded.K12.Sol
