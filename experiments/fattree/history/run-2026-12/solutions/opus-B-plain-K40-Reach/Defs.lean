import LeanBatfishLib
import experiments.fattree.spec.Properties.Reach

/-!
# Definitions of the CB-graph proof of `Reach` under the policy `plain`

The CB-graph has two predicates per router:

* `conn`: the next hop of every BGP session of the router resolves in its main RIB, and the
  origin (`edge0_0`) holds its connected route for the destination;
* `sel`: the router selects a BGP route for the destination, and every route it selects for
  the destination has an AS path no longer than its distance to the origin.

The invariant says that every selected route for the destination has a *valid* AS path (each
AS on it belongs to a router at most as far from the origin as the rest of the path is long)
at least as long as the router's distance, and that the routes for the destination in the main
RIB are base routes or selected BGP routes.

The facts about the network are Bool checks (`allChecks`), computed on the network.
-/

namespace FatTree.PlainReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The two converged predicates of a router. -/
inductive Idx
  | conn
  | sel
  deriving DecidableEq, Hashable, Repr

/-- What the proof is parameterized by, computed on the network. -/
structure Params where
  /-- The index of the origin, `edge0_0`. -/
  o : Nat
  /-- The origin's connected route for the destination. -/
  oRoute : Route
  /-- The origin's AS. -/
  asO : Nat
  /-- Distances to the origin, by router index. -/
  dist : Nat → Nat
  /-- The distance of the router of an AS. -/
  asDist : Nat → Nat
  /-- The router a router learns its shortest route from. -/
  parent : Nat → Nat

/-- The statements of the export policy Batfish generates for a Cisco neighbor without route
map: accept what the common export policy `cn` accepts. -/
def exportStmts (cn : String) : Array Statement :=
  #[.ifThen (.call cn) #[.static .exitAccept] #[.static .exitReject]]

/-- The export policy of session `s` (seen from the sender) accepts every route unchanged. -/
def exportShapeB (c : Configuration) (s : Bgp.Session) : Bool :=
  match c.routingPolicies.find? s.localEnd.af.exportPolicy with
  | some P =>
    match P.statements.toList with
    | [.ifThen (.call cn) ts fs] =>
      match ts.toList, fs.toList with
      | [.static .exitAccept], [.static .exitReject] =>
        match c.routingPolicies.find? cn with
        | some Q =>
          match Q.statements.toList with
          | [.static .returnTrue] => true
          | _ => false
        | none => false
      | _, _ => false
    | _ => false
  | none => false

/-- What the sending side of a session does: it advertises inactive routes, sends no
add-path, generates no route, never refuses a path for containing the peer's AS, and its
export policy accepts everything unchanged. -/
def exportOkB (k : Router) (s : Bgp.Session) : Bool :=
  s.advertiseInactive && !s.additionalPaths && s.localEnd.peer.generatedRoutes.isEmpty &&
    (match s.localEnd.af.capabilities.allowRemoteAsOut with
      | .always => true
      | _ => false) &&
    k.config.exportBgpFromBgpRib && exportShapeB k.config s

/-- The redistribution policies of a router, as `bgpStep` lists them. -/
def policiesOf (c : Configuration) (p : BgpProcess) : List (Option String × OriginMechanism) :=
  if c.exportBgpFromBgpRib then
    [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
  else [(p.redistributionPolicy, .redistribute)]

/-- A route the origin originates for the destination: empty AS path, from itself. -/
def localOkB (y : Route) : Bool :=
  y.network == dst && !y.generated &&
    match y.bgp with
    | some a => a.asPath.isEmpty && a.receivedFrom == .self && a.communities.toArray.isEmpty
    | none => false

/-- What redistributing the route `x` gives, under each redistribution policy. -/
def redistOkB (r : Router) (x : Route) : Bool :=
  match r.bgp with
  | none => false
  | some p => (policiesOf r.config p).all fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | none => true
    | some pol =>
      match Bgp.redistribute r.config p pol mech x with
      | .ok (some y) => localOkB y
      | _ => true

/-- Some redistribution policy turns `x` into a route. -/
def redistSomeB (r : Router) (x : Route) : Bool :=
  match r.bgp with
  | none => false
  | some p => (policiesOf r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | none => false
    | some pol =>
      match Bgp.redistribute r.config p pol mech x with
      | .ok (some _) => true
      | _ => false

variable (N : Network) (P : Params)

/-- An AS is at distance `d`, and only the origin's AS is at distance 0. -/
def asOkB (a d : Nat) : Bool := P.asDist a == d && (d != 0 || a == P.asO)

/-- The checks on a session of router `v`. -/
def linkOkB (v : Fin N.size) (l : BgpLink) : Bool :=
  let r := N.routers[v]
  decide (l.sender < N.size) && l.sender != v.val && l.session.isEbgp &&
    l.session.localEnd.af.importPolicy.isNone &&
    decide (P.dist v ≤ P.dist l.sender + 1) &&
    asOkB P l.session.localAs (P.dist v) && asOkB P l.session.remoteAs (P.dist l.sender) &&
    r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender) &&
    r.base.any (fun c => !c.nonRouting && c.network == Prefix.make l.session.remoteIp c.network.len) &&
    match N.routers[l.sender]? with
    | some k => exportOkB k l.session.reverse
    | none => false

/-- The checks on router `v`. -/
def routerOkB (v : Fin N.size) : Bool :=
  let r := N.routers[v]
  r.index == v.val && fwdRouterB r &&
    (match r.bgp with
      | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
      | none => false) &&
    r.announcements.isEmpty && r.config.exportBgpFromBgpRib && r.conditionalStatics.isEmpty &&
    r.vrf.generatedRoutes.isEmpty && r.isis.isNone && r.ospf.isNone &&
    r.base.all (fun y => y.network != dst || (v.val == P.o && y == P.oRoute)) &&
    r.bgpLinks.all (linkOkB N P v) &&
    if v.val = P.o then
      P.dist v == 0 && r.base.contains P.oRoute && !P.oRoute.nonRouting && P.oRoute.admin == 0 &&
        P.oRoute.metric == 0 && P.oRoute.network == dst && redistOkB r P.oRoute &&
        redistSomeB r P.oRoute
    else
      P.dist v != 0 && r.bgpLinks.any (fun l => l.sender == P.parent v && P.dist v == P.dist l.sender + 1)

/-- All the checks. -/
def allChecks : Bool := N.stepCheck && (List.finRange N.size).all (routerOkB N P)

/-! ## The CB-graph -/

variable {N} in
/-- The routes of the CB-graph: `conn` at every router, and `sel` at the origin. -/
def roots (ho : P.o < N.size) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := ⟨P.o, ho⟩, own := [.conn], concl := .sel }]

/-- The CB-edges: from each router's parent to it. -/
def edges : List (Edge N.size Idx) :=
  (List.finRange N.size).filterMap fun (v : Fin N.size) =>
    if h : v.val ≠ P.o ∧ P.parent v.val < N.size then
      some { src := ⟨P.parent v.val, h.2⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
    else none

/-- The targets: `sel` at every router. -/
def targets : List (Fin N.size × Idx) := (List.finRange N.size).map (·, .sel)

variable {N} in
/-- A chain to each target, found by search. -/
def cert (ho : P.o < N.size) (f : Fin N.size × Idx) : List Chain :=
  findChains (roots P ho) (edges N P) 1 f.1 f.2

variable {N} in
/-- Every target ends a chain. -/
def chainsCheck (ho : P.o < N.size) : Bool :=
  (targets N).all fun f => chainsOk (roots P ho) (edges N P) 0 f.1 f.2 (cert P ho f)

/-! ## Invariant and converged predicates -/

/-- An AS path whose ASes are single, each belonging to a router no farther from the origin
than the rest of the path is long; an AS at distance 0 is the origin's. -/
def ValidPath (p : AsPath) : Prop :=
  ∀ i (h : i < p.size), ∃ a, p[i] = AsSet.single a ∧ P.asDist a + i + 1 ≤ p.size ∧
    (P.asDist a = 0 → a = P.asO)

/-- A route for the destination that router `v` may select. -/
def Good (v : Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.generated = false ∧ a.communities.toArray = #[] ∧
    ValidPath P a.asPath ∧ P.dist v ≤ a.asPath.size

/-- The invariant of router `v`. -/
def Inv (v : Fin N.size) (s : RouterState) : Prop :=
  AllFwd s ∧ (∀ x ∈ s.main, x.network = dst → x ∈ N.routers[v].base ∨ x ∈ s.bgpBest) ∧
    ∀ r ∈ s.bgpBest, r.network = dst → Good P v r

/-- The converged predicates of router `v`. -/
def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, s => (∀ l ∈ N.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true) ∧
      (v.val = P.o → P.oRoute ∈ s.main)
  | .sel, s => (∃ r ∈ s.bgpBest, r.network = dst) ∧
      ∀ r ∈ s.bgpBest, r.network = dst → r.asPath.size ≤ P.dist v

end FatTree.PlainReach
