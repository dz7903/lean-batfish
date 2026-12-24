import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.Reject

/-!
# The checks computed on the network, and the CB-graph's parts

`U k` lists the routes for the destination that router `k` may hold. The checks below are
computed on the network and `U`; `Graph.lean` proves the CB-graph's verification conditions
from them.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The block: the destination prefix only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The routes for the destination router `k` may hold. -/
def Uof (Ua : Array (Array Route)) (k : Nat) : Array Route := Ua[k]?.getD #[]

/-- No menu: the checks that do not depend on what peers outside announce. -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- A route that may be a candidate of a BGP RIB: a redistributed route, or a learned one. -/
def candLike (x : Route) : Bool := x.nonRouting || decide (20 ≤ x.admin)

/-- A candidate route the router keeps for export once it is selected. -/
def keepB (c : Configuration) (x : Route) : Bool :=
  c.exportBgpFromBgpRib && (x.bgp.map (·.receivedFrom)) == some .self

/-! ## Indices: 0 = next hops resolve, 1 = own connected route, 2 = best route -/

/-- The converged predicates. -/
def Q (N : Network) (v : Fin N.size) : Nat → RouterState → Prop
  | 0, s => ∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true
  | 1, s => ∃ c ∈ s.main, c ∈ N.routers[v].base ∧ c.network = FatTree.dst
  | 2, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ candLike r = true ∧
      (keepB N.routers[v].config r = true ∨ (Rib.ofRoutes s.main).isActive r = true)
  | _, _ => False

/-! ## Checks on one router -/

/-- Every BGP neighbour's address is in a connected subnet the main RIB always keeps. -/
def connB (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.base.any fun b =>
    b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding &&
      b.network == Prefix.make l.session.remoteIp b.network.len

/-- Every import policy for peers outside the network rejects the destination outright. -/
def extB (r : Router) : Bool :=
  r.externalPeers.all fun (_, s) =>
    match s.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some P => rejectFirstB r.config P FatTree.dst
    | none => false

/-- What router `v` selects for the destination is kept for export, and its BGP candidates are
redistributed or have distance at least 20. -/
def bestB (r : Router) (Uv : Array Route) : Bool :=
  match r.bgp with
  | none => false
  | some p =>
    !(Bgp.ribSettings p).multipath && r.config.keepsAdmin && r.announcements.isEmpty &&
    p.aggregates.isEmpty &&
    r.externalPeers.all (fun e => decide (20 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
    r.bgpLinks.all (fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))) &&
    Uv.all fun x => !(blk x.network && candLike x) ||
      (x.nonRouting && keepB r.config x) ||
      (!x.nonRouting && r.base.all (outsideB blk ·.network) &&
        Uv.all fun y => !blk y.network || y.nonRouting ||
          !Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference x))

/-- The router originates the destination from its connected route. -/
def origB (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p =>
    r.base.any (fun c => blk c.network && c.admin == 0 && c.metric == 0 && !c.nonRouting) &&
    r.base.all fun c => !blk c.network ||
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech c with
          | .ok (some y) => blk y.network
          | _ => false
        | none => false

/-- Route `r` was originated by `edge0_0`, by computation. -/
def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

/-- The CB-edge over the link `l` into router `v`: every candidate route for the destination
its sender may select is exported over the link, imported, and has the session's remote address
as next hop. -/
def edgeB (N : Network) (Ua : Array (Array Route)) (v : Nat) (l : BgpLink) : Bool :=
  l.sender != v &&
  match N.routers[l.sender]?, N.routers[v]? with
  | some k, some r =>
    k.bgp.isSome && !l.session.reverse.additionalPaths &&
    (Uof Ua l.sender).all fun x => !(blk x.network && candLike x) ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => z.nextHop == .ip l.session.remoteIp
        | _ => false
      | _ => false
  | _, _ => false

/-! ## The CB-graph's roots and edges -/

def rootsOf (N : Network) (e0 : Fin N.size) : List (Root N.size Nat) :=
  (List.finRange N.size).map (fun v => { router := v, concl := 0 }) ++
    [{ router := e0, concl := 1 }, { router := e0, own := [1], concl := 2 }]

def edgesOf (N : Network) (Ua : Array (Array Route)) : List (Edge N.size Nat) :=
  (List.finRange N.size).flatMap fun v =>
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        if edgeB N Ua v.val l then
          some { src := ⟨l.sender, h⟩, prem := 2, dst := v, own := [0], concl := 2 }
        else none
      else none

/-! ## All checks -/

def routerB (N : Network) (Ua : Array (Array Route)) (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  r.index == i.val && N.blockRouterCheck blk (Uof Ua) menu0 r && extB r && connB r &&
    bestB r (Uof Ua i.val) &&
    (Uof Ua i.val).all (fun x => !blk x.network || fromOriginB x)

def allChecks (N : Network) (Ua : Array (Array Route)) (e0 : Fin N.size) (K : Nat) : Bool :=
  N.stepCheck && (List.finRange N.size).all (routerB N Ua) && origB N.routers[e0] &&
    let cl := closure (rootsOf N e0) (edgesOf N Ua) K
    (List.finRange N.size).all fun v => decide ((v, 2) ∈ cl)

end FatTreeTrial
