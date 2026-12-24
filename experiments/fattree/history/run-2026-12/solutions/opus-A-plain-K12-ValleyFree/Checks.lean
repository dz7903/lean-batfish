import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Policy

/-! Tables and checks on a fat tree with 12 pods, policy `plain`. The tables (distances to the
origin `d`, tiers along shortest paths `u`) are arguments, computed once. -/

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- `edge0_0`, the router that originates the destination. -/
def origin : Nat := 108
def originAs : Nat := 4200000200

variable (N : Network)

def links (i : Nat) : Array BgpLink := (N.routers[i]?.map (·.bgpLinks)).getD #[]

def asnT (i : Nat) : Nat := ((links N i)[0]?.map (·.session.localAs)).getD 0

def distStep (d : Array Nat) : Array Nat :=
  (Array.range 180).map fun i => if i == origin then 0 else
    (links N i).foldl (fun m l => min m (d[l.sender]! + 1)) d[i]!

def distTab : Array Nat :=
  (List.range 6).foldl (fun d _ => distStep N d) ((Array.replicate 180 100).set! origin 0)

/-- The tier of one hop of an AS path, as `pathTiers` computes it. -/
def tierF (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => tierOfAs N a
  | _, _ => none

def Ustep (d : Array Nat) (u : Array (List Nat)) : Array (List Nat) :=
  (Array.range 180).map fun i => if i == origin then [] else
    match (links N i).find? (fun l => d[i]! == d[l.sender]! + 1) with
    | some l => u[l.sender]! ++ [(tierOfAs N l.session.remoteAs).getD 9]
    | none => []

def Utab (d : Array Nat) : Array (List Nat) :=
  (List.range 6).foldl (fun u _ => Ustep N d u) (Array.replicate 180 [])

def plainRouterB (i : Nat) (r : Router) : Bool :=
  r.index == i && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  (i == origin || r.base.all (·.network != dst))

def linkB (d : Array Nat) (u : Array (List Nat)) (i : Nat) (l : BgpLink) : Bool :=
  let s := l.session
  l.sender < 180 && s.isEbgp && s.localEnd.af.importPolicy.isNone &&
  !s.reverse.additionalPaths && s.reverse.advertiseInactive &&
  s.remoteEnd.peer.generatedRoutes.isEmpty &&
  !s.remoteEnd.af.capabilities.sendCommunity &&
  !s.remoteEnd.af.capabilities.sendExtendedCommunity &&
  s.remoteEnd.af.capabilities.allowRemoteAsOut == .always &&
  (match N.routers[l.sender]? with
    | some k => match k.config.routingPolicies.find? s.remoteEnd.af.exportPolicy with
      | some pol => isAcceptAll k.config pol
      | none => false
    | none => false) &&
  decide (d[i]! ≤ d[l.sender]! + 1) && s.localAs == asnT N i && s.remoteAs == asnT N l.sender &&
  ((N.routers[i]?.map (·.base)).getD #[]).any (fun c =>
    c.network == Prefix.make s.remoteIp ⟨31, by decide⟩ && !c.nonRouting) &&
  (l.sender != origin || s.remoteAs == originAs) &&
  (i != origin || s.localAs == originAs) &&
  (d[i]! != d[l.sender]! + 1 ||
    (tierOfAs N s.remoteAs).map (u[l.sender]! ++ [·]) == some u[i]!)

def goodOriginB (y : Route) : Bool :=
  y.network == dst && !y.generated && y.nonRouting &&
  match y.bgp with
  | some a => a.asPath.isEmpty && a.communities == {} && a.receivedFrom == .self
  | none => false

def redistOk (r : Router) (p : BgpProcess) (c : Route) (name : Option String)
    (mech : OriginMechanism) : Bool :=
  match name.bind r.config.routingPolicies.find? with
  | none => true
  | some pol => match Bgp.redistribute r.config p pol mech c with
    | .ok (some y) => goodOriginB y
    | _ => true

def redistSome (r : Router) (p : BgpProcess) (c : Route) : Bool :=
  match p.redistributionPolicy.bind r.config.routingPolicies.find? with
  | none => false
  | some pol => match Bgp.redistribute r.config p pol .redistribute c with
    | .ok (some _) => true
    | _ => false

def originB : Bool :=
  match N.routers[origin]? with
  | none => false
  | some r => match r.bgp with
    | none => false
    | some p =>
      r.base.all (fun c => c.network != dst || (!c.nonRouting && !c.isBgpRoute &&
        redistOk r p c p.redistributionPolicy .redistribute &&
        redistOk r p c p.independentNetworkPolicy .network && redistSome r p c)) &&
      r.base.any (fun c => c.network == dst)

def allB (d : Array Nat) (u : Array (List Nat)) : Bool :=
  N.routers.size == 180 && d[origin]! == 0 && u[origin]! == [] &&
  (List.range 180).all (fun i =>
    plainRouterB i N.routers[i]! && fwdRouterB N.routers[i]! &&
    (links N i).all (linkB N d u i) &&
    (links N i).all (fun l => (links N i).all fun l' =>
      l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender) &&
    decide (d[i]! ≤ 4) &&
    (i == origin || (links N i).any fun l => d[i]! == d[l.sender]! + 1)) &&
  (List.range 180).all (fun i => (List.range 180).all fun j => asnT N i != asnT N j || i == j) &&
  originB N &&
  (List.finRange N.size).all fun i =>
    tier (hostOf N i) != some 0 || [[0], [0, 1, 0], [0, 1, 2, 1, 0]].contains (u[i.val]! ++ [0])

end FatTree.Plain.K12.Trial
