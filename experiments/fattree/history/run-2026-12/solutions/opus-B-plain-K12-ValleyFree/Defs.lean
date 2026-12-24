import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Transfer

/-!
# The CB-graph's predicates and the checks on the 12-pod `plain` fat tree

Distances are AS-path lengths from `edge0_0`, which originates the destination. Each router
`v` has a target list of tiers `T v`, those of its shortest paths; `dist v` is its length
minus one. The invariant says that every route for the destination a router holds has an AS
path of length at least `dist v`, and that one of length exactly `dist v` climbs through the
tiers `T v`, through ASes of routers closer than `v`.
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model

def N : Network := FatTree.Plain.K12.network

/-- Router `v` of network `M`. -/
def routerAt (M : Network) (v : Fin M.size) : Router := M.routers[v]

theorem N_size : N.size = 180 := by native_decide

/-- `edge0_0`, which originates the destination. -/
def e0 : Fin N.size := ⟨108, by rw [N_size]; decide⟩

/-- The tiers along a shortest path from `edge0_0` to a router, by its hostname. -/
def targetTiers (host : String) : List Nat :=
  if host = "edge0_0" then [0]
  else if host.startsWith "aggr0_" then [0, 1]
  else if host.startsWith "edge0_" then [0, 1, 0]
  else if host.startsWith "core" then [0, 1, 2]
  else if host.startsWith "aggr" then [0, 1, 2, 1]
  else [0, 1, 2, 1, 0]

def T (v : Fin N.size) : List Nat := targetTiers (hostOf N v)

/-- The distance of a router from `edge0_0`, in AS hops. -/
def dist (v : Fin N.size) : Nat := (T v).length - 1

/-- The distance of the router whose AS is `a`. -/
def dAS (a : Nat) : Nat :=
  match (List.finRange N.size).find? (fun v => asOf N v == some a) with
  | some v => dist v
  | none => 1000

/-- A route for the destination is good at router `v`. -/
def goodB (v : Fin N.size) (y : Route) : Bool :=
  dist v ≤ y.asPath.length &&
    (y.asPath.length != dist v ||
      (pathTiers N v y == some (T v) && y.asPath.all (fun s => s.asns.all (dAS · < dist v))))

/-- The invariant of router `v`. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop :=
  (∀ y ∈ x.main, y.network = dst → y ∈ (routerAt N v).base ∨ y.isBgpRoute = true) ∧
  (∀ y ∈ x.bgp, y.network = dst → goodB v y = true ∧ y.isBgpRoute = true) ∧
  (∀ y ∈ x.bgpBest, y.network = dst → goodB v y = true ∧ y.isBgpRoute = true)

/-- The converged predicates: the router's best route for the destination is a shortest one
(`best`); its main RIB resolves its BGP neighbors and holds its own routes for the
destination (`conn`). -/
inductive Idx
  | best
  | conn
  deriving DecidableEq

def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .best, x =>
    (∃ y ∈ x.bgpBest, y.network = dst ∧ y.asPath.length = dist v ∧
      ∃ b, y.bgp = some b ∧ b.communities = {}) ∧
    (∀ y ∈ x.bgpBest, y.network = dst → y.asPath.length = dist v)
  | .conn, x =>
    (∀ l ∈ (routerAt N v).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    (∀ y ∈ (routerAt N v).base, y.network = dst → y ∈ x.main)

/-! ## Checks -/

def plainSessionB (kc : Configuration) (s : Bgp.Session) : Bool :=
  s.isEbgp && s.remoteEnd.af.capabilities.allowRemoteAsOut == .always &&
  !s.remoteEnd.af.capabilities.sendCommunity && !s.remoteEnd.af.capabilities.sendExtendedCommunity &&
  s.localEnd.af.importPolicy.isNone &&
  match kc.routingPolicies.find? s.remoteEnd.af.exportPolicy with
  | some P => match acceptAllCall? P with
    | some name => match kc.routingPolicies.find? name with
      | some C => isReturnTrue C
      | none => false
    | none => false
  | none => false

/-- What router `v` originates for the destination. -/
def origOkB (v : Fin N.size) (z : Route) : Bool :=
  v == e0 && goodB v z && z.isBgpRoute && z.asPath.length == 0 &&
  match z.bgp with
  | some b => b.weight == 32768 && b.communities == {} && b.isTrackableLocal &&
      b.receivedFrom == .self
  | none => false

def redistOkB (v : Fin N.size) (r : Router) (p : BgpProcess) : Bool :=
  (bgpOrigination r.config p).all fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => r.base.all fun y => y.network != dst ||
        match Bgp.redistribute r.config p pol mech y with
        | .ok (some z) => origOkB v z
        | _ => true
    | none => true

/-- `edge0_0` originates a route from each of its routes for the destination. -/
def originatesB (r : Router) (p : BgpProcess) : Bool :=
  r.base.all fun y => y.network != dst ||
    (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech y with
        | .ok (some _) => true
        | _ => false
      | none => false

def linkOkB (v : Fin N.size) (r : Router) (l : BgpLink) : Bool :=
  if h : l.sender < N.size then
    let k : Fin N.size := ⟨l.sender, h⟩
    let kr := routerAt N k
    plainSessionB kr.config l.session &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    l.session.reverse.advertiseInactive &&
    kr.bgp.isSome &&
    decide (dist v ≤ dist k + 1) &&
    tierOfAs N l.session.remoteAs == tier (hostOf N k) &&
    dAS l.session.remoteAs == dist k && dAS l.session.localAs == dist v &&
    (dist v != dist k + 1 || match tier (hostOf N v) with
      | some tv => T v == T k ++ [tv]
      | none => false) &&
    r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender) &&
    r.base.any (fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding &&
      b.network == Prefix.make l.session.remoteIp b.network.len)
  else false

def routerOkB (v : Fin N.size) : Bool :=
  let r := routerAt N v
  r.index == v.val && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty && r.config.exportBgpFromBgpRib &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.base.all (fun y => y.network != dst || (y.admin == 0 && y.metric == 0 && !y.nonRouting)) &&
  (match r.bgp with
    | some p => !p.multipathEbgp && !p.multipathIbgp && p.aggregates.isEmpty && redistOkB v r p &&
        (v != e0 || originatesB r p)
    | none => false) &&
  r.bgpLinks.all (linkOkB v r)

def allOkB : Bool := (List.finRange N.size).all routerOkB

end FatTree.Plain.Trial
