import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import LeanBatfishLib
import experiments.fattree.runs.trial.Lemmas

/-!
# Definitions for the proof: the block of the destination and its finite route sets

`U k` lists every route for the destination (`FatTree.dst`) that router `k` can ever hold:
the closure, from what routers originate, of exporting and importing over each session and of
redistributing. It is computed here and checked by `blockRouterCheck`.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The block of networks: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The attribute policy of a generated route, as `sendFitsB` uses it. -/
def attrPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `r` imports over its link `l` of what the sender `k` exports of route `x`. -/
def carry (r k : Router) (l : BgpLink) (x : Route) : Array Route :=
  let s := l.session.reverse
  let imp (e : EvalM (Option Route)) : Array Route := match e with
    | .ok (some y) => match Bgp.importRoute r.config l.session y with
      | .ok (some z) => #[z]
      | _ => #[]
    | _ => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x (attrPol k)))

/-- What router `r` redistributes of route `x` into BGP. -/
def redist (r : Router) (x : Route) : Array Route :=
  match r.bgp with
  | none => #[]
  | some p => (Model.bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol mech x with
      | .ok (some y) => acc.push y
      | _ => acc
    | none => acc

/-- The links into each router, by sender: `(receiver, link)`. -/
def inLinks (N : Network) : Array (Array (Nat × BgpLink)) :=
  (List.range N.size).foldl (init := Array.replicate N.size #[]) fun acc r =>
    N.routers[r]!.bgpLinks.foldl (init := acc) fun acc l => acc.modify l.sender (·.push (r, l))

/-- The closure, by rounds from a frontier, with hash sets for membership. -/
def closure (N : Network) (fuel : Nat) : Array (Array Route) := Id.run do
  let links := inLinks N
  let mut U : Array (Array Route) := Array.replicate N.size #[]
  let mut seen : Array (Std.HashSet Route) := Array.replicate N.size {}
  let mut fr : Array (Nat × Route) := #[]
  for i in [0:N.size] do
    for y in N.routers[i]!.base do
      if blk y.network && !(seen[i]!).contains y then
        seen := seen.modify i (·.insert y); U := U.modify i (·.push y); fr := fr.push (i, y)
  for _ in [0:fuel] do
    if fr.isEmpty then break
    let mut next : Array (Nat × Route) := #[]
    for (k, x) in fr do
      for y in redist N.routers[k]! x do
        if blk y.network && !(seen[k]!).contains y then
          seen := seen.modify k (·.insert y); U := U.modify k (·.push y); next := next.push (k, y)
      for (r, l) in links[k]! do
        for y in carry N.routers[r]! N.routers[k]! l x do
          if blk y.network && !(seen[r]!).contains y then
            seen := seen.modify r (·.insert y); U := U.modify r (·.push y); next := next.push (r, y)
    fr := next
  return U

def Utab : Array (Array Route) := closure network 40


def U (k : Nat) : Array Route := Utab.getD k #[]

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-! ## Distances and checks -/

/-- Shortest distances, in AS hops, from `edge0_0` (router 12). -/
def distTab : Array Nat := #[1, 1, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 0, 2, 4, 4, 4, 4, 4, 4]

def dist (k : Nat) : Nat := distTab.getD k 0

/-- The length of a route's AS path, as BGP's preference compares it. -/
def plen (r : Route) : Nat := (r.bgp.getD {}).asPath.length

/-- The index of `edge0_0`, which originates the destination. -/
def origin : Nat := 12

/-- The block check of every router: the routes for the destination stay in `U`. -/
def blockCheck : Bool := (List.finRange network.size).all fun i =>
  network.blockRouterCheck blk U (fun _ _ => #[]) network.routers[i]

/-- Facts about one router, by computation. -/
def routerCheck (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.index == i.val &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.announcements.isEmpty &&
  r.bgpLinks.all (fun l => l.sender != i.val && decide (l.sender < network.size) &&
    l.session.localEnd.af.importPolicy.isNone && !l.session.reverse.additionalPaths &&
    (r.bgpLinks.all fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender) &&
    r.base.any (fun c => !c.nonRouting && c.admin == 0 && c.metric == 0 && !c.nonForwarding &&
      c.network == Prefix.make l.session.remoteIp c.network.len)) &&
  r.base.all (fun c => !blk c.network || (!c.nonRouting && c.admin == 0 && c.metric == 0)) &&
  (i.val == origin || r.base.all (fun c => !blk c.network))

/-- The routes for the destination of a router other than the origin are learned, with equal
weight, local preference, distance and metric. -/
def learnedCheck (i : Fin network.size) : Bool :=
  i.val == origin || (U i.val).all fun x => !blk x.network ||
    (x.isBgpRoute && (x.bgp.getD {}).weight == 0 && (x.bgp.getD {}).localPreference == 100 &&
      x.protocol == .bgp && !(x.bgp.getD {}).isTrackableLocal && !x.nonRouting &&
      x.admin == 20 && x.metric == 0)

/-- The origin keeps the routes for the destination it originates, and redistributes its
connected route. -/
def originCheck (i : Fin network.size) : Bool :=
  i.val != origin || (
  let r := network.routers[i]
  r.config.exportBgpFromBgpRib &&
  (U i.val).all (fun x => !blk x.network || !(x.nonRouting || (x.bgp.map (·.receivedFrom)).isSome) ||
    x.isBgpRoute) &&
  (U i.val).all (fun x => !blk x.network || !x.isBgpRoute ||
    (plen x == 0 && x.bgp.map (·.receivedFrom) == some .self)) &&
  r.base.any fun c => blk c.network && match r.bgp with
    | some p => (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech c with
          | .ok (some y) => blk y.network
          | _ => false
        | none => false
    | none => false)

/-- Over the link from `u` to `v`: a short route of `u` gives `v` a short route, and anything
`u` exports of its routes that are short if learned is short at `v`. -/
def edgeCheck (u v : Fin network.size) : Bool :=
  let r := network.routers[v]
  let k := network.routers[u]
  dist v.val == dist u.val + 1 && v.val != origin &&
  (r.bgpLinks.any fun l => l.sender == u.val) &&
  r.bgpLinks.all fun l => l.sender != u.val ||
    (U u.val).all fun x => !blk x.network ||
      ((x.isBgpRoute && !decide (plen x ≤ dist u.val)) ||
        (carry r k l x).all (fun z => decide (plen z ≤ dist v.val))) &&
      (!(x.isBgpRoute && decide (plen x ≤ dist u.val)) ||
        match Bgp.exportRoute k.config l.session.reverse x with
        | .ok (some e) => match Bgp.importRoute r.config l.session e with
          | .ok (some z) => decide (plen z ≤ dist v.val) && z.nextHop == .ip l.session.remoteIp &&
              blk z.network
          | _ => false
        | _ => false)

/-- At an edge router, a route that is short if learned is valley-free. -/
def finalCheck (i : Fin network.size) : Bool :=
  tier (hostOf network i) != some 0 || (U i.val).all fun x => !blk x.network ||
    (x.isBgpRoute && !decide (plen x ≤ dist i.val)) || valleyFreeB network i x

end FatTree.Plain.K4.Sol
