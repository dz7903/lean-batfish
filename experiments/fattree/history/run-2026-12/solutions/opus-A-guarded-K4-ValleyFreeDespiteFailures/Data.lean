import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the proof

* `U i`: the routes for the destination that router `i` may hold, a closure under origination,
  export and import (checked by `blockRouterCheck`);
* the next hops router `i` must resolve (`NH`), the connected route of `edge0_0` for the
  destination (`dstConn`);
* the links along which a route for the destination is sure to go (`edges`), and the routers
  reached from `edge0_0` along working links (`reachN`).
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def addR (acc : Array Route) (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => if blk y.network && !acc.contains y then acc.push y else acc
  | _ => acc

def attrOf (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

def growOne (N : Network) (U : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut acc := U.getD r.index #[]
  for b in r.base do
    if blk b.network && !acc.contains b then acc := acc.push b
  match r.bgp with
  | some p =>
    for (name, mech) in bgpOrigination r.config p do
      match name.bind r.config.routingPolicies.find? with
      | some pol =>
        for x in U.getD r.index #[] do
          if blk x.network then acc := addR acc (Bgp.redistribute r.config p pol mech x)
      | none => pure ()
  | none => pure ()
  for l in r.bgpLinks do
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      for x in U.getD l.sender #[] do
        if blk x.network then
          match Bgp.exportRoute k.config s x with
          | .ok (some y) => acc := addR acc (Bgp.importRoute r.config l.session y)
          | _ => pure ()
          if !x.isBgpRoute then
            match Bgp.exportMainRibRoute k.config s x (attrOf k) with
            | .ok (some y) => acc := addR acc (Bgp.importRoute r.config l.session y)
            | _ => pure ()
    | none => pure ()
  return acc

def grow (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (growOne N U)

def fixU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let V := grow N U; if V.map (·.size) == U.map (·.size) then U else fixU N n V

def Utab : Array (Array Route) := fixU network 50 (Array.replicate network.size #[])

def U (i : Nat) : Array Route := Utab.getD i #[]

def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Valley-free routes -/

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => upThenDownB l
  | none => false

/-! ## Next hops and the connected route of the destination -/

def root : Nat := 12

def NH (i : Nat) : List Ip := ((network.routers.getD i default).bgpLinks.toList.map (·.session.remoteIp))

/-- Router `i` has a connected (routing) route for a prefix of each of its next hops. -/
def nhCovered (i : Nat) : Bool :=
  (NH i).all fun nh => (network.routers.getD i default).base.any fun c =>
    !c.nonRouting && (List.finRange 33).any fun len => c.network == Prefix.make nh len

def dstConn : Route :=
  ((network.routers.getD root default).base.find? (·.network == FatTree.dst)).getD default

/-- The root's routing routes for the destination in `U` are its connected route. -/
def rootOnly : Bool :=
  (network.routers.getD root default).base.contains dstConn && !dstConn.nonRouting &&
  dstConn.network == FatTree.dst && dstConn.isBgpRoute == false &&
  (U root).all fun y => !(y.network == FatTree.dst) || y.nonRouting || y == dstConn

/-- The root redistributes its connected route into BGP. -/
def rootOrig : Bool :=
  match (network.routers.getD root default).bgp with
  | some p =>
    let c := (network.routers.getD root default).config
    (bgpOrigination c p).any fun (name, mech) =>
      match name.bind c.routingPolicies.find? with
      | some pol =>
        match Bgp.redistribute c p pol mech dstConn with
        | .ok (some y) => y.network == FatTree.dst
        | _ => false
      | none => false
  | none => false

/-! ## Links that carry the destination -/

/-- What `e` gives, imported by router `i` over `l`, is a route for the destination whose next
hop `i` resolves. -/
def impChk (r : Router) (i : Nat) (l : BgpLink) (e : EvalM (Option Route)) : Bool :=
  match e with
  | .ok (some e) =>
    match Bgp.importRoute r.config l.session e with
    | .ok (some z) =>
      z.network == FatTree.dst &&
        (match z.nextHop with
          | .ip nh => (NH i).contains nh
          | _ => false)
    | _ => false
  | _ => false

/-- Router `i` surely gets a route for the destination over its link `l` when the sender holds
one. -/
def sendChk (i : Nat) (l : BgpLink) : Bool :=
  match network.routers[l.sender]?, network.routers[i]? with
  | some k, some r =>
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    k.bgp.isSome && r.bgp.isSome && !(l.sender == i) && !(i == root) &&
    (U l.sender).all fun x => !(x.network == FatTree.dst) || (l.sender == root && x == dstConn) ||
      impChk r i l (Bgp.exportRoute k.config l.session.reverse x)
  | _, _ => false

/-- What the root imports of what its neighbors send, it does not take: none is a route for
the destination. -/
def noImp (r : Router) (l : BgpLink) (e : EvalM (Option Route)) : Bool :=
  match e with
  | .ok (some e) => noRoute (Bgp.importRoute r.config l.session e)
  | _ => true

def rootNoImp : Bool :=
  let r := network.routers.getD root default
  r.announcements.isEmpty && (match r.bgp with | some p => p.aggregates.isEmpty | none => false) && r.bgpLinks.all fun l =>
    match network.routers[l.sender]? with
    | some k =>
      !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
      (U l.sender).all fun x => !(x.network == FatTree.dst) ||
        (noImp r l (Bgp.exportRoute k.config l.session.reverse x) &&
          (x.isBgpRoute || noImp r l (Bgp.exportMainRibRoute k.config l.session.reverse x (attrOf k))))
    | none => false

def linkAt (i j : Nat) : Option BgpLink :=
  (network.routers[i]?).bind fun r => r.bgpLinks[j]?

def edgeChk (e : Nat × Nat) : Bool :=
  match linkAt e.1 e.2 with
  | some l => sendChk e.1 l
  | none => false

def edges : List (Nat × Nat) :=
  ((List.range network.size).flatMap fun i => (List.range 4).map fun j => (i, j)).filter edgeChk

def senderOf (e : Nat × Nat) : Nat := ((linkAt e.1 e.2).map (·.sender)).getD 0

def reachStep (fl : Nat → Nat → Bool) (R : List Nat) : List Nat :=
  R ++ (edges.filter fun e => R.contains (senderOf e) && !fl (senderOf e) e.1).map (·.1)

def reachN (fl : Nat → Nat → Bool) : Nat → List Nat
  | 0 => [root]
  | n + 1 => reachStep fl (reachN fl n)

/-- The failed links `F`, as a test on indices. -/
def flOf (F : List (Fin network.size × Fin network.size)) (u v : Nat) : Bool :=
  (FatTree.bothWays network F).any fun (a, b) => a.val == u && b.val == v

def coversB (F : List (Fin network.size × Fin network.size)) : Bool :=
  (List.finRange network.size).all fun e =>
    !(FatTree.tier (FatTree.hostOf network e) == some 0) || (reachN (flOf F) 6).contains e.val

def coverAll : Bool :=
  coversB [] && (List.finRange network.size).all fun a => (List.finRange network.size).all fun b =>
    a == b || coversB [(a, b)]

end FatTree.Guarded.K4.Trial

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model

def noSelf : Bool :=
  (List.finRange network.size).all fun i => network.routers[i].bgpLinks.all fun l => l.sender != i.val

def indexOk : Bool :=
  (List.finRange network.size).all fun i => network.routers[i].index == i.val

def vfCheck : Bool :=
  (List.finRange network.size).all fun i => (U i.val).all fun r => !(r.network == FatTree.dst) || vfB i r

def allChecks : Bool :=
  network.stepCheck && network.routers.all (network.blockRouterCheck blk U menu) &&
  network.routers.all fwdRouterB && indexOk && noSelf && vfCheck && rootOnly && rootOrig &&
  rootNoImp && (List.range network.size).all nhCovered && coverAll

end FatTree.Guarded.K4.Trial
