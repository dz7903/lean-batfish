import experiments.fattree.runs.trial.Universe

/-!
# Computed checks and the CB-graph's roots and edges

Stated for any network `N`, universe `U` and origin router `o`, so that proofs about them
never unfold the concrete network; `Facts.lean` instantiates them.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The converged predicates of a router. -/
inductive Idx
  /-- The main RIB resolves the addresses of the router's BGP peers. -/
  | conn
  /-- The main RIB has a routing route for the destination (the origin only). -/
  | dconn
  /-- The router selects a route for the destination that it sends on. -/
  | reach
  deriving DecidableEq, Repr, Hashable

/-- The addresses of a router's BGP peers. -/
def peerIps (r : Router) : Array Ip := r.bgpLinks.map (·.session.remoteIp)

/-- Some route of `rs` is a usable route for a prefix that contains `nh`. -/
def coversB (rs : Array Route) (nh : Ip) : Bool :=
  rs.any fun c => !c.nonRouting && !c.nonForwarding &&
    (List.range 33).any fun len => if h : len < 33 then c.network == Prefix.make nh ⟨len, h⟩ else false

/-- The next hop of a learned route resolves once the peers' addresses do. -/
def nhOk (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || (peerIps r).contains nh
  | _ => true

/-- A route that can be a best path: one originated (non-routing) or learned (distance 20). -/
def bestLike (x : Route) : Bool := x.nonRouting || decide (20 ≤ x.admin)

/-- The test of `linkCheck` on one route of the sender. -/
def sendOk (k r : Router) (l : BgpLink) (x : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse x with
  | .ok (some e) => match Bgp.importRoute r.config l.session e with
    | .ok (some z) => nhOk r z
    | _ => false
  | _ => false

/-- Over the link `l` of router `r`, every best-like route of `U l.sender` for the destination
is sent and accepted, with a next hop that resolves at `r`. -/
def linkCheck (N : Network) (U : Nat → Array Route) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k =>
    !l.session.reverse.additionalPaths &&
    (U l.sender).all fun x => !(dstBlock x.network) || !bestLike x || sendOk k r l x
  | none => false

/-- A router that receives the destination: none of its base routes is for it, and its routes
for it are routing routes. -/
def receiverCheck (U : Nat → Array Route) (v : Nat) (r : Router) : Bool :=
  r.base.all (outsideB dstBlock ·.network) &&
    (U v).all fun x => !(dstBlock x.network) || !x.nonRouting

def toFin (N : Network) (i : Nat) : Option (Fin N.size) :=
  if h : i < N.size then some ⟨i, h⟩ else none

def cbRoots (N : Network) (o : Nat) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    ((toFin N o).toList.flatMap fun v =>
      [{ router := v, concl := .dconn }, { router := v, own := [.dconn], concl := .reach }])

def cbEdges (N : Network) (U : Nat → Array Route) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    if receiverCheck U v.val N.routers[v] then
      (N.routers[v].bgpLinks.toList).flatMap fun l =>
        if linkCheck N U N.routers[v] l && l.sender != v.val then
          (toFin N l.sender).toList.map fun u =>
            { src := u, prem := .reach, dst := v, own := [.conn], concl := .reach }
        else []
    else []

end FatTree.Guarded.K12
