import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.PolicyLemma
import LeanBatfishLib

/-! Facts about the network, checked by computation. -/

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model

abbrev N : Network := network

/-- The AS of `edge0_0`. -/
def A0 : Nat := 4200000200
/-- The index of `edge0_0`. -/
def e00 : Nat := 300

def rtr (i : Nat) : Router := N.routers[i]!
def host (i : Nat) : String := (rtr i).config.hostname

/-- Kind (0 edge, 1 aggregation, 2 core), pod and index, from a hostname. -/
def decodeHost (h : String) : Nat × Nat × Nat :=
  let kind := if h.startsWith "edge" then 0 else if h.startsWith "aggr" then 1 else 2
  let rest := (h.drop 4).toString
  match rest.splitOn "_" with
  | [a, b] => (kind, a.toNat!, b.toNat!)
  | [a] => (kind, 0, a.toNat!)
  | _ => (9, 0, 0)

def decode (i : Nat) : Nat × Nat × Nat := decodeHost (host i)

def distOf : Nat × Nat × Nat → Nat
  | (0, 0, 0) => 0
  | (1, 0, _) => 1
  | (2, _, _) => 2
  | (0, 0, _) => 2
  | (1, _, _) => 3
  | _ => 4

def tiersOf : Nat × Nat × Nat → List Nat
  | (0, 0, 0) => [0]
  | (1, 0, _) => [0, 1]
  | (2, _, _) => [0, 1, 2]
  | (0, 0, _) => [0, 1, 0]
  | (1, _, _) => [0, 1, 2, 1]
  | _ => [0, 1, 2, 1, 0]

/-- Distance from `edge0_0`. -/
def dist (i : Nat) : Nat := distOf (decode i)
/-- The tiers of a shortest path from `edge0_0` to router `i`. -/
def T (i : Nat) : List Nat := tiersOf (decode i)

/-- The distance of the router with AS `a`. -/
def dOfAs (a : Nat) : Nat :=
  if a ≥ 4200100000 then 2 else
  let r := a - 4200000000
  let p := r / 1000
  let q := r % 1000
  if q ≥ 200 then (if p = 0 then (if q = 200 then 0 else 2) else 4)
  else (if p = 0 then 1 else 3)

def tierN (i : Nat) : Option Nat := tier (host i)

def acceptAllExport (k : Router) (s : Bgp.Session) : Bool :=
  match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
  | some P => acceptAllB k.config P
  | none => false

/-- The checks on a link `l` of router `i`. -/
def linkB (i : Nat) (l : BgpLink) : Bool :=
  let k := l.sender
  let s := l.session.reverse
  decide (k < 500) && k != i &&
  l.session.isEbgp && l.session.localEnd.af.importPolicy.isNone &&
  s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
  !s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity &&
  !s.additionalPaths && s.localEnd.peer.generatedRoutes.isEmpty &&
  acceptAllExport (rtr k) s &&
  dOfAs s.localAs == dist k && dOfAs l.session.localAs == dist i &&
  tierOfAs N s.localAs == tierN k && (tierN k).isSome && (tierN i).isSome &&
  (s.localAs != A0 || k == e00) && (k != e00 || s.localAs == A0) &&
  (l.session.localAs != A0 || i == e00) && (i != e00 || l.session.localAs == A0) &&
  decide (dist i ≤ dist k + 1) &&
  (dist i != dist k + 1 || (match tierN i with
    | some ti => T k ++ [ti] == T i
    | none => false)) &&
  (rtr i).base.any (fun b => !b.nonRouting && !b.nonForwarding &&
    b.network == Prefix.make s.localIp b.network.len) &&
  ((rtr i).bgpLinks.filter (·.session.remoteIp == l.session.remoteIp)).size == 1 &&
  s.advertiseInactive

def linksB (i : Nat) : Bool := (rtr i).bgpLinks.all (linkB i)

def isNoneRoute : EvalM (Option Route) → Bool
  | .ok none => true
  | _ => false

/-- The route `edge0_0` originates for the destination. -/
def y0B (y : Route) : Bool :=
  y.network == dst && !y.generated && y.asPath.isEmpty && y.nonRouting && y.bgp.isSome &&
  !(y.communities.contains Bgp.noAdvertise) && !(y.communities.contains Bgp.noExport) &&
  y.protocol != .ibgp

def isY0 : EvalM (Option Route) → Bool
  | .ok (some y) => y0B y
  | _ => false

def originB (i : Nat) : Bool :=
  let r := rtr i
  match r.bgp with
  | none => false
  | some p =>
    let pols : List (Option String × OriginMechanism) :=
      [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
    pols.all fun (name, mech) => match name.bind r.config.routingPolicies.find? with
      | none => true
      | some pol => r.base.all fun x => x.network != dst ||
          (if i == e00 then isY0 (Bgp.redistribute r.config p pol mech x)
           else isNoneRoute (Bgp.redistribute r.config p pol mech x))

def routerB (i : Nat) : Bool :=
  let r := rtr i
  r.index == i && r.announcements.isEmpty && r.config.exportBgpFromBgpRib &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone &&
  r.isis.isNone && fwdRouterB r &&
  (match r.bgp with
   | some p => p.aggregates.isEmpty && !p.multipathEbgp && !p.multipathIbgp
   | none => false) &&
  (r.base.filter (·.network == dst)).size == (if i == e00 then 1 else 0) &&
  linksB i && originB i && r.base.all (!·.nonRouting)

theorem size_eq : N.size = 500 := by native_decide
theorem stepCheck_ok : N.stepCheck = true := by native_decide
theorem routers_ok : ∀ i < 500, routerB i = true := by native_decide

def e00B : Bool := match (rtr e00).bgp with
  | some p => (p.redistributionPolicy.bind (rtr e00).config.routingPolicies.find?).isSome
  | none => false

theorem e00_ok : e00B = true := by native_decide

end FatTree.Plain.K20.Proof
