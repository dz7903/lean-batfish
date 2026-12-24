import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Steps

/-!
# Facts about the routers, checked by computation

`routerOkB` checks, router by router, what the proof needs of the configurations: which
processes and tables are empty, that the sessions are plain eBGP sessions (`peerOkB`) whose ASes
step along the AS graph (`LocalOk`), that each neighbor's address is in a connected subnet,
and, at `edge0_0`, that its connected route for the destination is redistributed into BGP
with an empty AS path.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model

def dstB (r : Route) : Bool := r.network == FatTree.dst

def modeAlwaysB : AllowRemoteAsOut → Bool
  | .always => true
  | _ => false

/-- A session of the fat tree, from the sender's side: what `PlainSession` asks. -/
def peerOkB (c : Configuration) (s : Bgp.Session) : Bool :=
  s.isEbgp && modeAlwaysB s.localEnd.af.capabilities.allowRemoteAsOut &&
    !s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity &&
    match c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | some pol => isPeerExport c pol
    | none => false

/-- The prefix of length 31 of an address. -/
def net31 (ip : Ip) : Prefix := Prefix.make ip ⟨31, by decide⟩

/-- A session of router `v` (router `r`). -/
def linkOkB (v : Nat) (r : Router) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some k =>
    l.sender != v && l.session.isEbgp && l.session.localEnd.af.importPolicy.isNone &&
    l.session.localAs == asv v && l.session.remoteAs == asv l.sender &&
    LocalOk (asv v) (asv l.sender) && peerOkB k.config l.session.reverse &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    r.base.any (fun b => !b.nonRouting && b.network == net31 l.session.remoteIp) &&
    r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender)

/-- A route `edge0_0` originates for the destination. -/
def originRouteB (z : Route) : Bool :=
  z.protocol == .bgp && z.nonRouting && !z.generated &&
    match z.bgp with
    | some a => a.asPath == #[] && a.communities == {} && a.receivedFrom == .self
    | none => false

/-- `edge0_0` redistributes its connected route for the destination. -/
def originB (r : Router) : Bool :=
  match r.bgp with
  | some p =>
    match p.redistributionPolicy.bind r.config.routingPolicies.find? with
    | some pol =>
      r.base.any dstB &&
      r.base.all fun b => !dstB b || (!b.nonRouting &&
        match Bgp.redistribute r.config p pol .redistribute b with
        | .ok (some z) => originRouteB z
        | _ => false)
    | none => false
  | none => false

def bgpOkB (p : BgpProcess) : Bool :=
  p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath && p.independentNetworkPolicy.isNone

def routerOkB (v : Nat) : Bool :=
  match network.routers[v]? with
  | none => false
  | some r =>
    r.index == v && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
    r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty && r.config.exportBgpFromBgpRib &&
    !r.config.generateBgpAggregatesFromMainRib && fwdRouterB r &&
    (match r.bgp with
      | some p => bgpOkB p
      | none => false) &&
    r.base.all (fun b => !dstB b || v == o) &&
    r.bgpLinks.all (linkOkB v r) &&
    (v != o || originB r) &&
    (tier r.config.hostname != some 0 ||
      (shape (asv v) == [] || shape (asv v) == [some 1, some 0] || shape (asv v) == [some 1, some 2, some 1, some 0]))

def allRoutersOkB : Bool := (List.range network.size).all routerOkB

theorem allRoutersOk : allRoutersOkB = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem o_lt : o < network.size := by native_decide

end FatTree.Plain.K20.Sol
