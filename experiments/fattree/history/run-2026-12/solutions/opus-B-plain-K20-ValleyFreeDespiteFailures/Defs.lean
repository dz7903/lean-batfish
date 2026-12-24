import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Definitions for the CB-graph of a fat tree under the policy `plain`

Distances to `edge0_0` and the "mode" of each router (whether its shortest paths only climb),
the per-route invariant, the converged predicates, and the checks computed on the network.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model FatTree

/-! ## Distances and modes, by hostname -/

/-- The hop distance from `edge0_0` of the router named `h`. -/
def dOf (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "core" then 2
  else if h.startsWith "edge0_" then 2
  else if h.startsWith "aggr" then 3
  else 4

/-- Whether the shortest paths of the router named `h` from `edge0_0` only climb. -/
def upOf (h : String) : Bool :=
  h == "edge0_0" || h.startsWith "aggr0_" || h.startsWith "core"

section
variable (N : Network)

def host (i : Nat) : String := (N.routers[i]?.map (·.config.hostname)).getD ""
def dist (i : Nat) : Nat := dOf (host N i)
def up (i : Nat) : Bool := upOf (host N i)
def tierN (i : Nat) : Nat := (tier (host N i)).getD 0

/-- The distance of the router whose AS is `a`. -/
def asDist (a : Nat) : Option Nat :=
  (List.finRange N.size).findSome? fun i => if asOf N i = some a then some (dist N i.val) else none

/-- The tiers of the ASes of an AS path, from the origin, as `pathTiers` computes them. -/
def tiersOf (p : AsPath) : Option (List Nat) :=
  p.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => tierOfAs N a
    | _, _ => none

/-- An AS path at a router of distance `d`, mode `u` and tier `t`: at least `d` long, and if
exactly `d` long, valley-free (climbing only, in mode up), through ASes of smaller distance. -/
def PathOk (d : Nat) (u : Bool) (t : Nat) (p : AsPath) : Prop :=
  d ≤ p.length ∧ (p.length = d →
    (∃ ts, tiersOf N p = some ts ∧ UpThenDown (ts ++ [t]) ∧
      (u = true → (ts ++ [t]).Pairwise (· ≤ ·))) ∧
    ∀ s ∈ p, ∀ a ∈ s.asns, ∃ k, asDist N a = some k ∧ k < d)

variable (e0 : Nat) (R0 C0 : Route)

/-- A route for the destination at router `v`. -/
def RouteOk (v : Nat) (r : Route) : Prop :=
  r.network = dst → ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧ a.communities = {} ∧
    r.generated = false ∧ PathOk N (dist N v) (up N v) (tierN N v) a.asPath ∧
    (a.receivedFrom = .self → v = e0 ∧ r = R0) ∧
    (a.receivedFrom ≠ .self → a.weight = 0 ∧ a.localPreference = 100 ∧
      a.originMechanism = .learned)

/-- The invariant of router `v`. -/
def Inv (v : Nat) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgpBest, RouteOk N e0 R0 v r) ∧
  (∀ r ∈ x.main, r.network = dst → r.isBgpRoute = true ∨ (v = e0 ∧ r = C0))

inductive Idx
  | conn
  | best
  deriving DecidableEq, Repr, Hashable

/-- The converged predicates. -/
def Q (v : Nat) : Idx → RouterState → Prop
  | .conn, x => (∀ l ∈ (N.routers[v]?.map (·.bgpLinks)).getD #[],
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
      (v = e0 → C0 ∈ x.main)
  | .best, x => (∃ r, Selects x r) ∧ ∀ r ∈ x.bgpBest, r.network = dst → r.asPath.length = dist N v

end

/-! ## Checks -/

/-- The export policy accepts every route unchanged: `If (call common) exitAccept exitReject`
where `common` is `ReturnTrue`. -/
def trivialExport (c : Configuration) (name : String) : Bool :=
  match c.routingPolicies.find? name with
  | none => false
  | some p => match p.statements.toList with
    | [.ifThen (.call common) ts fs] =>
      ts.toList.length == 1 && fs.toList.length == 1 &&
      (match ts.toList, fs.toList with
        | [.static .exitAccept], [.static .exitReject] => true
        | _, _ => false) &&
      (match c.routingPolicies.find? common with
        | some q => match q.statements.toList with
          | [.static .returnTrue] => true
          | _ => false
        | none => false)
    | _ => false

/-- A connected route of `r` covers `ip`, and always enters the main RIB. -/
def coversB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun C => !C.nonRouting && !C.nonForwarding && C.admin == 0 && C.metric == 0 &&
    C.network == Prefix.make ip C.network.len

section
variable (N : Network) (e0 : Nat) (R0 C0 : Route)

/-- The checks on a link `l` of router `v`. -/
def linkB (v : Nat) (r : Router) (l : BgpLink) : Bool :=
  let u := l.sender
  let s := l.session
  decide (u < N.size) && u != v && s.isEbgp &&
  !s.additionalPaths && !s.reverse.additionalPaths && s.reverse.advertiseInactive &&
  s.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always &&
  !s.reverse.localEnd.af.capabilities.sendCommunity &&
  !s.reverse.localEnd.af.capabilities.sendExtendedCommunity &&
  s.reverse.localEnd.peer.generatedRoutes.isEmpty &&
  s.localEnd.af.importPolicy.isNone &&
  (match N.routers[u]? with
    | some k => trivialExport k.config s.reverse.localEnd.af.exportPolicy
    | none => false) &&
  coversB r s.remoteIp &&
  (r.bgpLinks.all fun l' => l'.session.remoteIp != s.remoteIp || l'.sender == u) &&
  asDist N s.localAs == some (dist N v) &&
  decide (dist N v ≤ dist N u + 1) &&
  (dist N v != dist N u + 1 ||
    (asDist N s.remoteAs == some (dist N u) &&
     tierOfAs N s.remoteAs == some (tierN N u) &&
     (up N u || (decide (tierN N v ≤ tierN N u) && !up N v)) &&
     (!up N u || decide (tierN N u ≤ tierN N v) || !up N v)))

/-- The checks on router `v`. -/
def routerB (v : Nat) (r : Router) : Bool :=
  r.index == v && r.config.exportBgpFromBgpRib && r.announcements.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone &&
  r.isis.isNone && r.addPathSessions.isEmpty && r.externalPeers.isEmpty &&
  (tier (host N v)).isSome &&
  (match r.bgp with
    | some p => !p.multipathEbgp && !p.multipathIbgp && p.aggregates.isEmpty &&
      p.independentNetworkPolicy.isNone &&
      (if v == e0 then
        (match p.redistributionPolicy.bind r.config.routingPolicies.find? with
          | some pol => (match Bgp.redistribute r.config p pol .redistribute C0 with
            | .ok (some y) => y == R0
            | _ => false)
          | none => false)
       else true)
    | none => false) &&
  (r.base.all fun x => x.network != dst || (v == e0 && x == C0)) &&
  r.bgpLinks.all (linkB N v r)

/-- All the checks. -/
def checkB : Bool :=
  N.stepCheck && decide (e0 < N.size) && dist N e0 == 0 && up N e0 && tierN N e0 == 0 &&
  (N.routers.zipIdx.all fun (r, v) => routerB N e0 R0 C0 v r) &&
  C0.network == dst && C0.bgp.isNone && !C0.nonRouting &&
  (N.routers[e0]?.map (·.base.contains C0)).getD false && C0.admin == 0 && C0.metric == 0 &&
  R0.network == dst && R0.protocol == .bgp && R0.generated == false && R0.asPath == #[] &&
  (match R0.bgp with
    | some a => a.communities == {} && a.receivedFrom == .self && a.weight == 32768 &&
      a.localPreference == 100 && a.pathId.isNone && a.isTrackableLocal
    | none => false)

end

end FatTreeVF
