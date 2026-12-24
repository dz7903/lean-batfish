import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the CB-graph of the 20-pod `irregular` fat tree

`blk` is the block of the destination; `uStep` adds to each router's candidate routes what its
configuration and its sessions can make of its neighbors' candidates (the steps
`Network.blockRouterCheck` tests), and `U` is the fixed point reached from the base routes.
-/

namespace FatTree.Irregular.K20.CB

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def addOpt (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network && !acc.contains y then acc.push y else acc
  | _ => acc

/-- One round: what router `r` can hold for the block, from the candidates `U`. -/
def uRouter (N : Network) (U : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut acc := U.getD r.index #[]
  for y in r.base do
    if blk y.network && !acc.contains y then acc := acc.push y
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in U.getD r.index #[] do
          if blk x.network then acc := addOpt acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := N.routers[l.sender]? then
      let s := l.session.reverse
      for x in U.getD l.sender #[] do
        if blk x.network then
          if let .ok (some y) := Bgp.exportRoute k.config s x then
            acc := addOpt acc (Bgp.importRoute r.config l.session y)
          if !x.isBgpRoute then
            if let .ok (some y) := Bgp.exportMainRibRoute k.config s x fun g =>
                (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                  gr.attributePolicy.bind k.config.routingPolicies.find? then
              acc := addOpt acc (Bgp.importRoute r.config l.session y)
  return acc

def uStep (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (uRouter N U)

def uIter (N : Network) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => uStep N (uIter N n)

/-- No routes from outside. -/
def menu (_ : Nat) (_ : Ip) : Array Route := #[]

/-- The indices of the predicates: next hops resolve (`conn`), a route for the destination
that the router sends on (`reach`). -/
inductive Idx | conn | reach
  deriving DecidableEq, Hashable, Repr

section
variable (N : Network) (U : Nat → Array Route)

/-- The origin of the destination. -/
def isOrigin (v : Fin N.size) : Bool := hostOf N v == "edge0_0"

/-- The addresses of the BGP neighbors of router `v`. -/
def nhs (v : Fin N.size) : List Ip :=
  N.routers[v].bgpLinks.toList.map (·.session.remoteIp)

/-- A route of the most preferred key, usable for forwarding. -/
def zeroRoute (c : Route) : Bool :=
  c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding

/-- Base routes of router `v` for the destination, which its main RIB always has. -/
def needC (v : Fin N.size) : List Route :=
  N.routers[v].base.toList.filter fun c => blk c.network && zeroRoute c

/-- Each neighbor address is covered by a base route of the best key. -/
def connOkB (v : Fin N.size) : Bool :=
  (nhs N v).all fun nh => N.routers[v].base.any fun c =>
    zeroRoute c && c.network == Prefix.make nh c.network.len

/-- What router `v` (state `x`) needs to send route `r`. -/
def keepB (v : Fin N.size) (x : RouterState) (r : Route) : Bool :=
  (N.routers[v].config.exportBgpFromBgpRib &&
    (r.bgp.map (·.receivedFrom)) == some .self) ||
  (Rib.ofRoutes x.main).isActive r

/-- The imported route `z` resolves at `v` once its neighbors' addresses do. -/
def nhOk (v : Fin N.size) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => (nhs N v).contains nh
  | _ => true

/-- Every candidate of the sender of link `l` of `v` for the destination that is not a
connected route is sent over the link and accepted, with a next hop that resolves. -/
def linkGood (v : Fin N.size) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    k.bgp.isSome && !l.session.reverse.additionalPaths &&
    (U l.sender).all fun r =>
      !blk r.network || r.protocol == .connected ||
        match Bgp.exportRoute k.config l.session.reverse r with
        | .ok (some e) => match Bgp.importRoute N.routers[v].config l.session e with
          | .ok (some z) => nhOk N v z
          | _ => false
        | _ => false

/-- Lists of tiers that climb, then descend. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def valleyFreeB (v : Fin N.size) (r : Route) : Bool :=
  match pathTiers N v r with
  | some l => upThenDownB l
  | none => false

/-- The origin's checks. -/
def originCheck (v : Fin N.size) : Bool :=
  let r := N.routers[v]
  r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty &&
      (needC N v).any (fun c => (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech c with
          | .ok (some y) => blk y.network
          | _ => false
        | none => false)
    | none => false) &&
  (U v).all (fun x => !blk x.network || x.protocol == .connected ||
    (r.config.exportBgpFromBgpRib && (x.bgp.map (·.receivedFrom)) == some .self))

/-- The checks of the other routers. -/
def otherCheck (v : Fin N.size) : Bool :=
  let r := N.routers[v]
  r.base.all (fun c => !blk c.network) &&
  (U v).all (fun x => !blk x.network || (!x.nonRouting && x.protocol != .connected))

/-- The checks on router `v`. -/
def routerCheck (v : Fin N.size) : Bool :=
  let r := N.routers[v]
  r.index == v.val && N.blockRouterCheck blk U menu r && connOkB N v &&
  r.bgpLinks.all (fun l => l.sender != v.val) &&
  (U v).all (fun x => !blk x.network || valleyFreeB N v x) &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  if isOrigin N v then originCheck N U v else otherCheck N U v

def allChecks : Bool := N.stepCheck && (List.finRange N.size).all (routerCheck N U)

end

/-- The candidate routes of each router for the destination. -/
def Uarr : Array (Array Route) := uIter network 7

/-- The candidate routes of router `k`. -/
def U (k : Nat) : Array Route := Uarr.getD k #[]

section
variable (N : Network) (U : Nat → Array Route)
open LeanBatfish.Theory IndexedCBGraph

/-- The CB-roots: every router's next hops resolve; the origin sends the destination once its
own connected route is in its main RIB. -/
def roots : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
  ((List.finRange N.size).filter (isOrigin N)).map
    (fun v => { router := v, own := [.conn], concl := .reach })

/-- The CB-edge of link `l` of router `v`, if its sender sends the destination over it. -/
def edgeOf (v : Fin N.size) (l : BgpLink) : Option (Edge N.size Idx) :=
  if h : l.sender < N.size then
    if l.sender != v.val && linkGood N U v l then
      some { src := ⟨l.sender, h⟩, prem := .reach, dst := v, own := [.conn], concl := .reach }
    else none
  else none

/-- The CB-edges: the links over which a router other than the origin learns the destination. -/
def edges : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    if isOrigin N v then [] else N.routers[v].bgpLinks.toList.filterMap (edgeOf N U v)

/-- The predicates the requirement needs: every edge router reaches the destination. -/
def targets : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun v => tier (hostOf N v) == some 0).map (·, .reach)

/-- The chains of the certificate, from a search `S` over the CB-graph: found by search, or,
for the origin, its root repeated. -/
def certWith (S : Search N.size Idx) (k : Nat) (f : Fin N.size × Idx) : List Chain :=
  if isOrigin N f.1 then
    List.replicate (k + 1) { root := N.size, edges := [] }
  else S.findChains (k + 1) f.1 f.2

def chainsCheckWith (R : List (Root N.size Idx)) (E : List (Edge N.size Idx)) (k : Nat) : Bool :=
  let S := Search.make R E
  (targets N).all fun f => chainsOk R E k f.1 f.2 (certWith N S k f)

end

end FatTree.Irregular.K20.CB
