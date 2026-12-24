import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Computable checks on a fat-tree network

Everything the proof needs to know about a concrete network, as boolean checks.
-/

namespace FatTree.VF

open LeanBatfish LeanBatfish.Model

variable (N : Network)

/-- The router at index `i`, or the default router. -/
def rt (i : Nat) : Router := N.routers.getD i default

/-- The AS of router `i`: the local AS of its first session. -/
def asn (i : Nat) : Nat := ((rt N i).bgpLinks[0]?.map (·.session.localAs)).getD 0

/-- The index of `edge0_0`. -/
def origin : Nat := (N.routers.findIdx? fun r => r.config.hostname == "edge0_0").getD 0

/-- Hop distances to the origin, by `rounds` rounds of relaxation. -/
def distAux (rounds : Nat) : Array Nat :=
  match rounds with
  | 0 => (Array.replicate N.size 1000).set! (origin N) 0
  | n + 1 =>
    let D := distAux n
    N.routers.mapIdx fun i r =>
      r.bgpLinks.foldl (fun m l => min m (D.getD l.sender 1000 + 1)) (D.getD i 1000)

def distArr : Array Nat := distAux N 8

variable (o : Nat) (D : Array Nat)

def dist (i : Nat) : Nat := D.getD i 1000

/-- The tier of router `i`, by its hostname. -/
def tierN (i : Nat) : Nat := ((tier (rt N i).config.hostname)).getD 3

/-- The routers on the way up: the origin, the aggregation routers of its pod, the cores. -/
def up (i : Nat) : Bool :=
  let h := (rt N i).config.hostname
  i == o || h.startsWith "aggr0_" || h.startsWith "core"

/-- The routes the origin originates for `dst` from its base routes. -/
def origRoutes : List Route :=
  let r := rt N o
  match r.bgp with
  | none => []
  | some p =>
    let c := r.config
    r.base.toList.flatMap fun x =>
      (bgpOrigination c p).filterMap fun (name, mech) =>
        match name.bind c.routingPolicies.find? with
        | none => none
        | some pol => match Bgp.redistribute c p pol mech x with
          | .ok (some y) => if y.network = dst then some y else none
          | _ => none

def commonName : String := "~BGP_COMMON_EXPORT_POLICY:default~"

/-- The policy is `if common() then accept else reject`. -/
def exportShape (p : RoutingPolicy) : Bool :=
  match p.statements.toList with
  | [.ifThen (.call n) ts fs] => n == commonName &&
    (match ts.toList, fs.toList with
     | [.static .exitAccept], [.static .exitReject] => true
     | _, _ => false)
  | _ => false

/-- The policy is `return true`. -/
def commonShape (p : RoutingPolicy) : Bool :=
  match p.statements.toList with
  | [.static .returnTrue] => true
  | _ => false

def exportOkB (c : Configuration) (name : String) : Bool :=
  (match c.routingPolicies.find? name with | some p => exportShape p | none => false) &&
  (match c.routingPolicies.find? commonName with | some p => commonShape p | none => false)

/-- A connected route of the router covers address `ip`. -/
def coversB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun z => !z.nonRouting && !z.nonForwarding && z.network == Prefix.make ip z.network.len

/-- The checks of one session, received by router `i` from `l.sender`. -/
def linkB (i : Nat) (l : BgpLink) : Bool :=
  let s := l.session.reverse
  let k := rt N l.sender
  decide (l.sender < N.size) && l.sender != i &&
  l.session.isEbgp && l.session.localAs == asn N i && l.session.remoteAs == asn N l.sender &&
  l.session.localEnd.af.importPolicy.isNone &&
  !s.additionalPaths && s.localEnd.peer.generatedRoutes.isEmpty &&
  s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
  !s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity &&
  s.advertiseInactive &&
  k.config.exportBgpFromBgpRib && exportOkB k.config s.localEnd.af.exportPolicy &&
  coversB (rt N i) l.session.remoteIp &&
  decide (dist D i ≤ dist D l.sender + 1) &&
  -- valley-free steps
  (if dist D l.sender + 1 == dist D i then
    (if up N o i then up N o l.sender && decide (tierN N l.sender ≤ tierN N i)
     else up N o l.sender || decide (tierN N i ≤ tierN N l.sender))
   else true)

def routerB (i : Nat) : Bool :=
  let r := rt N i
  r.index == i &&
  (match r.bgp with
   | some p => p.aggregates.isEmpty && !p.multipathEbgp && !p.multipathIbgp
   | none => false) &&
  r.announcements.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospf.isNone && r.isis.isNone && r.config.exportBgpFromBgpRib &&
  r.base.all (fun z => !z.nonForwarding && !z.isBgpRoute) &&
  (i == o || r.base.all (fun z => z.network != dst)) &&
  r.bgpLinks.all (linkB N o D i) &&
  r.bgpLinks.all (fun l => r.bgpLinks.all fun l2 => l.session.remoteIp != l2.session.remoteIp || l.sender == l2.sender) &&
  (i == o || r.bgpLinks.any (fun l => dist D l.sender + 1 == dist D i)) &&
  decide (dist D i ≤ 4) &&
  (tier (rt N i).config.hostname).isSome &&
  tierOfAs N (asn N i) == tier (rt N i).config.hostname

/-- The origin's own routes for `dst`. -/
def originB : Bool :=
  let r := rt N o
  decide (o < N.size) && dist D o == 0 && up N o o &&
  (origRoutes N o).all (fun y => y.asPath.isEmpty && y.nonRouting && y.bgp.isSome && !y.generated &&
    !y.communities.contains Bgp.noAdvertise && !y.communities.contains Bgp.noExport) &&
  r.base.any (fun z => z.network == dst && !z.nonRouting) &&
  (match r.bgp with
   | some p => r.base.all fun x => x.network != dst ||
      (match p.redistributionPolicy.bind r.config.routingPolicies.find? with
       | some pol => match Bgp.redistribute r.config p pol .redistribute x with
         | .ok (some y) => y.network == dst
         | _ => false
       | none => false)
   | none => false)

/-- AS numbers are distinct. -/
def allDistinct : List Nat → Bool
  | [] => true
  | a :: t => !t.contains a && allDistinct t

def asnInjB : Bool := allDistinct ((List.range N.size).map (asn N))

def checkWith : Bool :=
  N.stepCheck && originB N o D && asnInjB N && (List.range N.size).all (routerB N o D)

def check : Bool := checkWith N (origin N) (distArr N)

end FatTree.VF
