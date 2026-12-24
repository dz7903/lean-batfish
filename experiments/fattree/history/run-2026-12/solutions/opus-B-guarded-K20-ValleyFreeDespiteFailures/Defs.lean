import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed parts of the CB-graph proof

Generic in the network `N` and the index `o` of the router that originates the destination.

* `Utab N`: for each router, a finite list of routes that over-approximates what it can hold
  for the destination (`FatTree.dst`), computed by a few rounds of propagation; the proof does
  not trust it, it checks (`Network.blockRouterCheck`) that the list is closed under updates.
* The checks behind the CB-roots and CB-edges, each on one router or one link.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The block of networks: the destination only. -/
def blk (p : Prefix) : Bool := decide (p = FatTree.dst)

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- What a route `x` of router `k` becomes at the receiver of session `s'`. -/
def sendR (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session) (x : Route) :
    Array Route :=
  let imp : EvalM (Option Route) → Array Route := fun e => match e with
    | .ok (some y) => optR (Bgp.importRoute c s' y)
    | _ => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

def genR (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let Ur := U[r.index]!
  let base := r.base.filter (blk ·.network)
  let orig := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (Ur.filter (blk ·.network)).flatMap fun x =>
            optR (Bgp.redistribute r.config p pol mech x)
        | none => #[]
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l => match N.routers[l.sender]? with
    | some k => (U[l.sender]!.filter (blk ·.network)).flatMap
        (sendR k l.session.reverse r.config l.session)
    | none => #[]
  (base ++ orig ++ recv).filter (blk ·.network)

def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r => dedup (U[r.index]! ++ genR N U r)

def iterU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => iterU N n (stepU N U)

/-- The routes each router may hold for the destination. -/
def Utab (N : Network) (rounds : Nat) : Array (Array Route) :=
  iterU N rounds (N.routers.map fun _ => #[])

/-- No routes from outside. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Valley-free routes, by computation -/

def upThenDownB (l : List Nat) : Bool :=
  decide (∃ k, k < l.length + 1 ∧ (l.take k).Pairwise (· ≤ ·) ∧ (l.drop k).Pairwise (· ≥ ·))

def valleyFreeB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upThenDownB l
  | none => false

/-! ## Checks for the CB-roots and CB-edges -/

/-- Prefix `pfx` contains address `nh`. -/
def coversB (pfx : Prefix) (nh : Ip) : Bool :=
  (List.finRange 33).any fun len => decide (pfx = Prefix.make nh len)

/-- Every route of `U` whose next hop is an address has it covered by a configured route. -/
def connB (r : Router) (U : Array Route) : Bool :=
  U.all fun z => match z.nextHop with
    | .ip nh => z.protocol == .aggregate ||
        r.base.any fun b => !b.nonRouting && !b.nonForwarding && coversB b.network nh
    | _ => true

/-- Router `v`, other than the origin, may get a converged route over its links. -/
def plainB (N : Network) (U : Nat → Array Route) (v : Fin N.size) : Bool :=
  N.routers[v].base.all (outsideB blk ·.network) &&
  (U v).all (fun y => y.bgp.isSome && !y.nonRouting) &&
  (match N.routers[v].bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false)

/-- Over link `l` of router `v`, every route its sender `u` may select and send is exported,
imported and among `U v`. -/
def linkB (N : Network) (U : Nat → Array Route) (u v : Fin N.size) (l : BgpLink) : Bool :=
  l.sender == u.val && !l.session.reverse.additionalPaths &&
  N.routers[u].bgp.isSome &&
  (U u).all fun w => !blk w.network || !w.bgp.isSome ||
    match Bgp.exportRoute N.routers[u].config l.session.reverse w with
    | .ok (some e) => match Bgp.importRoute N.routers[v].config l.session e with
      | .ok (some z) => (U v).contains z
      | _ => false
    | _ => false

/-- The origin `o`: it has a configured route for the destination, originates a BGP route from
what its main RIB holds for it, and takes nothing for it from its neighbors. -/
def originB (N : Network) (U : Nat → Array Route) (o : Fin N.size) : Bool :=
  let r := N.routers[o]
  r.base.any (fun b => decide (b.network = FatTree.dst) && !b.nonRouting) &&
  r.announcements.isEmpty &&
  r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p =>
      p.aggregates.isEmpty &&
      (match p.redistributionPolicy.bind r.config.routingPolicies.find? with
        | some pol => (U o).all fun y => !blk y.network || y.nonRouting ||
            match Bgp.redistribute r.config p pol .redistribute y with
            | .ok (some _) => true
            | _ => false
        | none => false)
    | none => false) &&
  (U o).all (fun y => !blk y.network || !y.nonRouting ||
    (y.bgp.isSome && (y.bgp.map (·.receivedFrom)) == some .self)) &&
  r.bgpLinks.all fun l =>
    match N.routers[l.sender]? with
    | some k => !l.session.reverse.additionalPaths &&
        l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
        inU blk (U l.sender) (sendFitsB blk #[] k l.session.reverse r.config l.session)
    | none => true

/-- The CB-roots: `false` is the connected predicate (for the origin: its main RIB has a route
for the destination), `true` the route predicate. -/
def rootCands (N : Network) (o : Fin N.size) : List (Root N.size Bool) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := false }) ++
    [{ router := o, own := [false], concl := true }]

def rootOkB (N : Network) (U : Nat → Array Route) (o : Fin N.size) (r : Root N.size Bool) : Bool :=
  (decide (r.concl = false) && decide (r.own = []) &&
      ((decide (r.router = o) && originB N U o) ||
        (decide (r.router ≠ o) && connB N.routers[r.router] (U r.router)))) ||
    (decide (r.concl = true) && decide (r.own = [false]) && decide (r.router = o) &&
      originB N U o)

def edgeCands (N : Network) : List (Edge N.size Bool) :=
  (List.finRange N.size).flatMap fun v =>
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        some { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }
      else none

def edgeOkB (N : Network) (U : Nat → Array Route) (o : Fin N.size) (e : Edge N.size Bool) :
    Bool :=
  decide (e.prem = true) && decide (e.concl = true) && decide (e.own = [false]) &&
    decide (e.dst ≠ o) && decide (e.src ≠ e.dst) && plainB N U e.dst &&
    N.routers[e.dst].bgpLinks.any (linkB N U e.src e.dst)

def roots (N : Network) (U : Nat → Array Route) (o : Fin N.size) : List (Root N.size Bool) :=
  (rootCands N o).filter (rootOkB N U o)

def edges (N : Network) (U : Nat → Array Route) (o : Fin N.size) : List (Edge N.size Bool) :=
  (edgeCands N).filter (edgeOkB N U o)

/-! ## Global checks -/

def isEdgeB (N : Network) (i : Fin N.size) : Bool :=
  decide (FatTree.tier (FatTree.hostOf N i) = some 0)

def targets (N : Network) : List (Fin N.size × Bool) :=
  ((List.finRange N.size).filter (isEdgeB N)).map (·, true)

/-- Checks on every router. -/
def routerB (N : Network) (U : Nat → Array Route) (i : Fin N.size) : Bool :=
  decide (N.routers[i].index = i.val) &&
  N.blockRouterCheck blk U menu N.routers[i] &&
  fwdRouterB N.routers[i] &&
  N.routers[i].bgpLinks.all (fun l => l.sender != i.val) &&
  (U i).all fun r => !blk r.network || valleyFreeB N i r

def allB (N : Network) (U : Nat → Array Route) : Bool :=
  N.stepCheck && (List.finRange N.size).all (routerB N U)

end FatTreeVF
