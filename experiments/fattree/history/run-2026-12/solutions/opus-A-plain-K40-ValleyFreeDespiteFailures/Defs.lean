import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.PolicyId

/-! Facts about the network computed by evaluation. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model

/-- The index of `edge0_0`. -/
def oIdx : Nat := (network.routers.findIdx? (·.config.hostname == "edge0_0")).getD 0

/-- The AS of router `j`. -/
def asNum (j : Nat) : Nat :=
  ((network.routers[j]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

def infty : Nat := 1000

/-- One round of relaxing distances to `edge0_0` along BGP sessions. -/
def relax (D : Array Nat) : Array Nat :=
  network.routers.mapIdx fun i r =>
    r.bgpLinks.foldl (fun m l => min m (D.getD l.sender infty + 1)) (D.getD i infty)

def distArr : Array Nat :=
  Nat.repeat relax 6 ((Array.replicate network.size infty).set! oIdx 0)

/-- The distance (in BGP sessions) from router `j` to `edge0_0`. -/
def dist (j : Nat) : Nat := distArr.getD j infty

def tierN (j : Nat) : Option Nat :=
  if h : j < network.size then tier (hostOf network ⟨j, h⟩) else none

/-- The routes router `r` originates for the destination. -/
def origOf (r : Router) : Array Route :=
  match r.bgp with
  | none => #[]
  | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
    | none => #[]
    | some pol => (r.base.filter (·.network == dst)).filterMap fun y =>
        match Bgp.redistribute r.config p pol .redistribute y with
        | .ok (some z) => some z
        | _ => none

/-- The routes `edge0_0` originates for the destination. -/
def origRoutes : Array Route := origOf network.routers[oIdx]!

def origOk (z : Route) : Bool :=
  z.network == dst && z.asPath == #[] && z.bgp.isSome && z.communities == {} &&
    z.nonRouting && !z.generated

def oCheckR (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
    | none => false
    | some pol => r.base.any (·.network == dst) &&
        (r.base.filter (·.network == dst)).all fun y =>
          y.bgp.isNone && !y.nonRouting &&
          (match Bgp.redistribute r.config p pol .redistribute y with
            | .ok (some z) => origOk z
            | _ => false)

def oCheck : Bool := oCheckR network.routers[oIdx]!

def linkCheck (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  l.sender < network.size && l.sender != i && l.session.isEbgp &&
  l.session.localAs == asNum i && l.session.remoteAs == asNum l.sender &&
  l.session.localEnd.af.importPolicy.isNone &&
  (let s := l.session.reverse
   let k := network.routers[l.sender]!
   !s.additionalPaths && s.advertiseInactive && s.localEnd.peer.generatedRoutes.isEmpty &&
   s.localEnd.af.capabilities.sendCommunity == false &&
   s.localEnd.af.capabilities.sendExtendedCommunity == false &&
   s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
   k.config.exportBgpFromBgpRib &&
   (match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
    | some P => expShape k.config P.statements
    | none => false)) &&
  dist i ≤ dist l.sender + 1 &&
  r.base.any (fun y => y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ && !y.nonRouting) &&
  r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender) &&
  (dist i != 3 || dist l.sender != 2 || tierN l.sender == some 2)

def routerCheck (i : Nat) (r : Router) : Bool :=
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath &&
        p.independentNetworkPolicy.isNone
    | none => false) &&
  r.announcements.isEmpty && r.config.exportBgpFromBgpRib && r.ospf.isNone && r.isis.isNone &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.index == i &&
  (i == oIdx || r.base.all (·.network != dst)) &&
  r.bgpLinks.all (linkCheck i r) &&
  (dist i != 1 || tierN i == some 1) && (dist i != 3 || tierN i == some 1) &&
  (tierN i != some 0 || i == oIdx || dist i == 2 || dist i == 4) &&
  tierOfAs network (asNum i) == tierN i

def allCheck : Bool :=
  oIdx < network.size && dist oIdx == 0 && tierN oIdx == some 0 && oCheck &&
  network.routers.size == 2000 &&
  (List.range network.size).all fun i => routerCheck i network.routers[i]!

def asInj : Bool :=
  let as := (List.range network.size).map asNum |>.toArray
  (List.range network.size).all fun i => (List.range network.size).all fun j => j == i || as[j]! != as[i]!

theorem allCheck_true : allCheck = true := by native_decide
theorem asInj_true : asInj = true := by native_decide

end FatTree.Plain.K40.Proof

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model

def nbrs (i : Nat) : List Nat := (network.routers[i]!).bgpLinks.toList.map (·.sender)

def firstWith (i d : Nat) : Nat := ((nbrs i).find? (fun j => dist j == d)).getD 0

/-- The `t`-th path from edge router `e` to `edge0_0`. -/
def pathOf (e t : Nat) : List Nat :=
  let j1 := (nbrs e).getD t 0
  if dist e == 2 then [e, j1, oIdx] else
  let j2 := firstWith j1 2
  let j3 := firstWith j2 1
  [e, j1, j2, j3, oIdx]

def chainOk : List Nat → Bool
  | u :: v :: rest => (nbrs u).contains v && dist v + 1 == dist u && chainOk (v :: rest)
  | [u] => u == oIdx
  | [] => false

def pairs (p : List Nat) : List (Nat × Nat) := p.zip p.tail

def edgeIn (a b : Nat) (p : List Nat) : Bool :=
  (pairs p).any fun (u, v) => (a == u && b == v) || (a == v && b == u)

def pathsCheck (e : Nat) : Bool :=
  (List.range 20).all (fun t => chainOk (pathOf e t) && (pathOf e t).head? == some e) &&
  (List.range 20).all fun t1 => (List.range 20).all fun t2 =>
    t1 == t2 || (pairs (pathOf e t1)).all fun (u, v) => !edgeIn u v (pathOf e t2)

def allPaths : Bool :=
  (List.range network.size).all fun e => tierN e != some 0 || e == oIdx || pathsCheck e

theorem allPaths_true : allPaths = true := by native_decide

end FatTree.Plain.K40.Proof

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model

/-- The attribute policy `exports_inBlock` uses for main-RIB exports of router `k`. -/
def attrOf (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

def shapedB (x : Route) (path : AsPath) (nh : Ip) : Bool :=
  match x.bgp with
  | some a => a.weight == 0 && a.localPreference == 100 && a.communities == {} &&
      x.protocol == .bgp && !x.generated && a.asPath == path && x.nextHop == .ip nh &&
      x.network == dst
  | none => false

def oMainExp : Bool :=
  (List.range network.size).all fun i =>
    (network.routers[i]!).bgpLinks.all fun l =>
      l.sender != oIdx ||
        ((network.routers[oIdx]!).base.filter (·.network == dst)).all fun y =>
          match Bgp.exportMainRibRoute (network.routers[oIdx]!).config l.session.reverse y
              (attrOf network.routers[oIdx]!) with
          | .ok (some x) => shapedB x #[AsSet.single (asNum oIdx)] l.session.remoteIp
          | _ => true

theorem oMainExp_true : oMainExp = true := by native_decide

theorem fwd_true : network.routers.all fwdRouterB = true := by native_decide

end FatTree.Plain.K40.Proof

namespace FatTree.Plain.K40.Proof
theorem origOk_all : origRoutes.all origOk = true := by native_decide
end FatTree.Plain.K40.Proof
