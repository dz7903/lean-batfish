import experiments.fattree.runs.trial.Possible
import experiments.fattree.spec.Properties.ValleyFree

/-!
# The plan of the CB-graph, and the checks on it

`plan N` computes what the CB-graph of `Graph.lean` needs: the routes for the destination each
router may hold (`possible`), the next hops it must resolve, the origin `edge0_0`, a tree of
CB-edges from the origin (breadth first over the BGP sessions), and each router's chain of
edges in the tree. Nothing computed here is trusted: `allOk` checks it, by computation.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The converged predicates of a router. -/
inductive Idx
  /-- The main RIB resolves the next hops of the routes the router learns. -/
  | conn
  /-- The main RIB has a route for the destination (at the origin). -/
  | dstMain
  /-- The router selects a route for the destination that it sends on. -/
  | best
  deriving DecidableEq, Repr

structure Plan where
  U : Array (Array Route)
  NH : Array (Array Ip)
  origin : Nat
  edges : Array (Nat × Nat)
  chain : Array (List Nat)
  deriving Inhabited

namespace Plan

variable (P : Plan)

def u (k : Nat) : Array Route := P.U.getD k #[]
def nh (k : Nat) : Array Ip := P.NH.getD k #[]

end Plan

/-! ## Computing the plan -/

def nextHops (rs : Array Route) : Array Ip :=
  rs.foldl (init := #[]) fun acc r => match r.nextHop with
    | .ip ip => if acc.contains ip then acc else acc.push ip
    | _ => acc

/-- Breadth first from `o` over the BGP sessions: for each router reached, its parent. -/
def bfs (N : Network) (o : Nat) : Array (Option Nat) × Array Nat := Id.run do
  -- successors: `v` reads `u` over a session, so the CB-edge goes from `u` to `v`.
  let mut succ : Array (Array Nat) := Array.replicate N.size #[]
  for v in [0:N.size] do
    for l in (N.routers[v]!).bgpLinks do
      if l.sender < N.size then
        succ := succ.modify l.sender (·.push v)
  let mut parent : Array (Option Nat) := Array.replicate N.size none
  let mut seen : Array Bool := (Array.replicate N.size false).set! o true
  let mut order : Array Nat := #[o]
  let mut i := 0
  for _ in [0:N.size] do
    if h : i < order.size then
      let u := order[i]
      i := i + 1
      for v in succ.getD u #[] do
        if !seen.getD v true then
          seen := seen.set! v true
          parent := parent.set! v (some u)
          order := order.push v
  return (parent, order)

def origin (N : Network) : Nat :=
  (N.routers.findIdx? fun r => r.config.hostname == "edge0_0").getD 0

def plan (N : Network) : Plan := Id.run do
  let U := possible N
  let o := origin N
  let (parent, order) := bfs N o
  let mut edges : Array (Nat × Nat) := #[]
  let mut chain : Array (List Nat) := Array.replicate N.size []
  for v in order do
    match parent.getD v none with
    | some u =>
      chain := chain.set! v (chain.getD u [] ++ [edges.size])
      edges := edges.push (u, v)
    | none => pure ()
  return { U, NH := U.map nextHops, origin := o, edges, chain }

/-! ## The checks -/

/-- A list of tiers that climbs then descends, by computation. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def valleyFreeB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => upThenDownB l
  | none => false

/-- The route may be a BGP candidate: redistributed, or with a BGP distance. -/
def candLike (w : Route) : Bool := w.nonRouting || decide (1 ≤ w.admin)

/-- The router's BGP process and sessions. -/
def bgpOkB (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p =>
    r.config.exportBgpFromBgpRib && r.config.keepsAdmin && r.announcements.isEmpty &&
      p.aggregates.isEmpty && r.externalPeers.isEmpty &&
      r.bgpLinks.all fun l =>
        decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- The router sends on the route it selects: it originated it, or the route is active. -/
def keepB (r : Router) (U : Array Route) : Bool :=
  match r.bgp with
  | none => false
  | some p => U.all fun w => !block w.network || !candLike w ||
      (w.bgp.map (·.receivedFrom) == some .self) ||
      (!w.nonRouting && r.base.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath)

/-- The router's connected routes resolve the next hops `nh`. -/
def connB (r : Router) (nh : Array Ip) : Bool :=
  nh.all fun ip => r.base.any fun c => !c.nonRouting && c.network == Prefix.make ip c.network.len

/-- The origin has the destination among its base routes, and redistributes into BGP every
route for the destination it may hold in its main RIB. -/
def originB (r : Router) (U : Array Route) : Bool :=
  r.base.any (fun c => !c.nonRouting && c.network == dst) &&
  match r.bgp with
  | none => false
  | some p => U.all fun w => !block w.network || w.nonRouting ||
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech w with
          | .ok (some z) => z.network == dst
          | _ => false
        | none => false

/-- The route the receiver learns over the session, from route `w` of the sender. -/
def sendsB (k r : Router) (l : BgpLink) (nh : Array Ip) (w : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse w with
  | .ok (some y) => match Bgp.importRoute r.config l.session y with
    | .ok (some z) => z.network == dst && match z.nextHop with
      | .ip ip => nh.contains ip
      | _ => true
    | _ => false
  | _ => false

/-- A CB-edge from `u` to `v`: `v` learns from `u` every route `u` may select. -/
def edgeB (N : Network) (P : Plan) (e : Nat × Nat) : Bool :=
  match N.routers[e.1]?, N.routers[e.2]? with
  | some k, some r => e.1 != e.2 &&
    r.bgpLinks.any fun l => l.sender == e.1 && !l.session.reverse.additionalPaths &&
      (P.u e.1).all fun w => !block w.network || !candLike w || sendsB k r l (P.nh e.2) w
  | _, _ => false

/-- Checks on each router. -/
def routerB (N : Network) (P : Plan) (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  r.index == i.val && bgpOkB r && N.blockRouterCheck block P.u (fun _ _ => #[]) r &&
    fwdRouterB r && keepB r (P.u i) && connB r (P.nh i) &&
    (P.u i).all fun w => !block w.network || valleyFreeB N i w

/-! ## The CB-graph's roots and edges -/

def roots (N : Network) (P : Plan) : List (Root N.size Idx) :=
  (if h : P.origin < N.size then
    [{ router := ⟨P.origin, h⟩, own := [.dstMain], concl := .best },
     { router := ⟨P.origin, h⟩, own := [], concl := .dstMain }] else []) ++
  (List.finRange N.size).map fun v => { router := v, own := [], concl := .conn }

def edges (N : Network) (P : Plan) : List (Edge N.size Idx) :=
  P.edges.toList.filterMap fun (u, v) =>
    if h : u < N.size ∧ v < N.size then
      some { src := ⟨u, h.1⟩, prem := .best, dst := ⟨v, h.2⟩, own := [.conn], concl := .best }
    else none

def targets (N : Network) : List (Fin N.size × Idx) :=
  (List.finRange N.size).map fun v => (v, .best)

/-- All the checks. -/
def allOk (N : Network) (P : Plan) : Bool :=
  N.stepCheck &&
  (match N.routers[P.origin]? with
    | some r => originB r (P.u P.origin)
    | none => false) &&
  P.edges.all (edgeB N P) &&
  (List.finRange N.size).all (routerB N P) &&
  (targets N).all fun f =>
    chainsOk (roots N P) (edges N P) 0 f.1 f.2 [{ root := 0, edges := P.chain.getD f.1 [] }]

end FatTree.Trial
