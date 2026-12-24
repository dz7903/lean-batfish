import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Definitions for the CB-graph proof of valley-free routing at edge routers

Generic over a network `N` and the router `o` that originates the destination (`edge0_0`).
The facts about a concrete network are Boolean checks (`netCheck`), settled by computation.

* `dist v`: hop distance of router `v` from `o`, read off its AS number (fat-tree numbering).
* `canonD d`: the labels (tier, distance) of the ASes of a shortest path, most recent first.
* `Good`, `Inv`: the invariant on the routes for the destination.
* `Q v .m`: `v`'s main RIB resolves its BGP neighbors (and has the destination at `o`);
  `Q v .q`: `v` selects a route for the destination and all its selected routes have length
  `dist v`.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

/-- Distance from `edge0_0`, by AS number. -/
def dAs (a : Nat) : Nat :=
  if 4200100000 ≤ a then 2 else
  let r := a - 4200000000
  let p := r / 1000
  let k := r % 1000
  if k < 200 then (if p = 0 then 1 else 3)
  else if p = 0 then (if k = 200 then 0 else 2) else 4

/-- Tier, by AS number. -/
def tierA (a : Nat) : Nat :=
  if 4200100000 ≤ a then 2 else if (a - 4200000000) % 1000 < 200 then 1 else 0

/-- The (tier, distance) labels of the ASes of a shortest path to a router at distance `d`,
from the neighbor to the origin. -/
def canonD : Nat → List (Nat × Nat)
  | 0 => []
  | 1 => [(0, 0)]
  | 2 => [(1, 1), (0, 0)]
  | 3 => [(2, 2), (1, 1), (0, 0)]
  | _ => [(1, 3), (2, 2), (1, 1), (0, 0)]

/-- Indices of the converged predicates. -/
inductive Idx
  | m
  | q
  deriving DecidableEq, Repr, Hashable

section
variable (N : Network)

def asn (i : Fin N.size) : Nat := (asOf N i).getD 0

def dist (i : Fin N.size) : Nat := dAs (asn N i)

def lab (a : Nat) : Option Nat × Nat := (tierOfAs N a, dAs a)

def segLab (s : AsSet) : Option (Option Nat × Nat) :=
  match s.asns.toList, s.confederation with
  | [a], false => some (lab N a)
  | _, _ => none

/-- The AS path is a shortest path to a router at distance `k`. -/
def Canonical (k : Nat) (p : AsPath) : Prop :=
  p.toList.map (segLab N) = (canonD k).map fun x => some (some x.1, x.2)

variable (o : Fin N.size)

/-- A route for the destination that router `v` may select. -/
structure Good (v : Fin N.size) (r : Route) : Prop where
  bgp : r.bgp.isSome = true
  gen : r.generated = false
  comm : r.communities = {}
  lower : dist N v ≤ r.asPath.length
  canon : r.asPath.length = dist N v → Canonical N (dist N v) r.asPath
  origin : if v = o then r.asPath = #[] else Bgp.AsPath.containsAs r.asPath (asn N o) = true

/-- The invariant of router `v`. -/
structure Inv (v : Fin N.size) (x : RouterState) : Prop where
  fwd : AllFwd x
  best : ∀ r ∈ x.bgpBest, r.network = dst → Good N o v r
  main : ∀ r ∈ x.main, r.network = dst →
    if v = o then r ∈ N.routers[v].base else r.isBgpRoute = true

/-- The converged predicates. -/
def Q : Fin N.size → Idx → RouterState → Prop
  | v, .m, x => (∀ l ∈ N.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
      (v = o → ∃ y ∈ x.main, y.network = dst)
  | v, .q, x => (∃ r ∈ x.bgpBest, r.network = dst ∧ r.asPath.length = dist N v) ∧
      ∀ r ∈ x.bgpBest, r.network = dst → r.asPath.length = dist N v

end

/-! ## Checks -/

/-- The statements are the single static statement `t`. -/
def isStaticOnly (t : StaticStatementType) (xs : Array Statement) : Bool :=
  match xs.toList with
  | [.static t'] => t' == t
  | _ => false

/-- `if <call nm> then exitAccept else exitReject`: the policy it calls. -/
def acceptCall? : Statement → Option String
  | .ifThen (.call nm) ts fs =>
    if isStaticOnly .exitAccept ts && isStaticOnly .exitReject fs then some nm else none
  | _ => none

/-- The policy `name` of `c` accepts everything and changes nothing. -/
def acceptAllB (c : Configuration) (name : String) : Bool :=
  match c.routingPolicies.find? name with
  | none => false
  | some pol =>
    match pol.statements.toList with
    | [st] =>
      match acceptCall? st with
      | some nm =>
        match c.routingPolicies.find? nm with
        | some q => isStaticOnly .returnTrue q.statements
        | none => false
      | none => false
    | _ => false

section
variable (N : Network) (o : Fin N.size)

/-- The checks on a BGP session of router `v`. -/
def linkCheck (v : Fin N.size) (l : BgpLink) : Bool :=
  if h : l.sender < N.size then
    let u : Fin N.size := ⟨l.sender, h⟩
    let s := l.session
    let su := N.routers[u]
    decide (u ≠ v) && s.isEbgp && s.localAs == asn N v && s.remoteAs == asn N u &&
      asn N u != asn N v &&
      s.localEnd.af.importPolicy.isNone &&
      acceptAllB su.config s.remoteEnd.af.exportPolicy &&
      !s.remoteEnd.af.capabilities.sendCommunity &&
      !s.remoteEnd.af.capabilities.sendExtendedCommunity &&
      s.remoteEnd.af.capabilities.allowRemoteAsOut == .always &&
      !s.reverse.additionalPaths && s.reverse.advertiseInactive &&
      s.remoteEnd.peer.generatedRoutes.isEmpty &&
      su.bgp.isSome &&
      decide (dist N v ≤ dist N u + 1) &&
      (dist N u + 1 != dist N v ||
        (canonD (dist N v) == (tierA (asn N u), dist N u) :: canonD (dist N u) &&
          !((canonD (dist N u)).map (·.2)).contains (dist N v))) &&
      N.routers[v].base.any (fun b => b.network == Prefix.make s.remoteIp b.network.len &&
        !b.nonRouting)
  else false

/-- What `o` originates for the destination from a base route. -/
def originGood (y : Route) : Bool :=
  y.bgp.isSome && !y.generated && y.communities == {} && y.asPath.isEmpty && y.network == dst &&
    y.nonRouting

def redistGood (c : Configuration) (p : BgpProcess) (name : Option String)
    (mech : OriginMechanism) (x : Route) : Bool :=
  match name.bind c.routingPolicies.find? with
  | none => true
  | some pol =>
    match Bgp.redistribute c p pol mech x with
    | .ok (some y) => originGood y
    | _ => true

def redistSome (c : Configuration) (p : BgpProcess) (x : Route) : Bool :=
  match p.redistributionPolicy.bind c.routingPolicies.find? with
  | none => false
  | some pol =>
    match Bgp.redistribute c p pol .redistribute x with
    | .ok (some y) => originGood y
    | _ => false

/-- The checks on `o`'s base routes for the destination. -/
def originCheck (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p =>
    r.base.any (fun b => b.network == dst && !b.nonRouting) &&
    r.base.all fun b => b.network != dst ||
      (!b.isBgpRoute && redistSome r.config p b &&
        redistGood r.config p p.redistributionPolicy .redistribute b &&
        redistGood r.config p p.independentNetworkPolicy .network b)

/-- The checks on router `v`. -/
def routerCheck (v : Fin N.size) : Bool :=
  let r := N.routers[v]
  r.index == v.val && fwdRouterB r &&
    (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
    r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
    r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty && r.config.exportBgpFromBgpRib &&
    r.bgpLinks.all (linkCheck N v) &&
    r.bgpLinks.all (fun l => r.bgpLinks.all fun l' =>
      l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender) &&
    tierOfAs N (asn N v) == some (tierA (asn N v)) &&
    (tier (hostOf N v) != some 0 || [0, 2, 4].contains (dist N v)) &&
    (if v = o then originCheck r && dist N v == 0
      else r.base.all fun b => b.network != dst)

/-- All checks. -/
def netCheck : Bool := (List.finRange N.size).all (routerCheck N o)

end

end FatTreeVF
