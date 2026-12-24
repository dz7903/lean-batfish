import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOrigin
import LeanBatfishLib

/-!
# Computed facts about the fat tree with 4 pods, policy `open`

The routes each router can ever hold for the destination (`U`), computed as a fixpoint of what
routers originate and pass on, and the computable checks the proof relies on.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model FatTree

/-- The block of networks: the destination only. -/
def blk (p : Prefix) : Bool := p == dst

def optL (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => #[y]
  | _ => #[]

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if blk y.network && !a.contains y then a.push y else a) acc

/-- One round: what router `i` may hold for the destination, given what each router may hold. -/
def grow (U : Nat → Array Route) (i : Nat) : Array Route :=
  let r := network.routers[i]!
  let base := addNew (U i) r.base
  let orig := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => addNew acc ((U i).flatMap fun x => optL (Bgp.redistribute r.config p pol mech x))
        | none => acc) base
    | none => base
  r.bgpLinks.foldl (fun acc l =>
    let k := network.routers[l.sender]!
    let s := l.session.reverse
    addNew acc ((U l.sender).flatMap fun x =>
      (optL (Bgp.exportRoute k.config s x)).flatMap
        (fun y => optL (Bgp.importRoute r.config l.session y)) ++
      (if x.isBgpRoute then #[] else (optL (Bgp.exportMainRibRoute k.config s x)).flatMap
        (fun y => optL (Bgp.importRoute r.config l.session y))))) orig

def iterA : Nat → Array (Array Route)
  | 0 => Array.replicate 20 #[]
  | n + 1 => let A := iterA n; (Array.range 20).map (grow fun i => A.getD i #[])

/-- The routes for the destination each router may hold (a fixpoint of `grow`). -/
def Utab : Array (Array Route) := iterA 6

def U (i : Nat) : Array Route := Utab.getD i #[]

/-- What peers outside the network may announce in the block, once the announcements the
routers refuse are left out: nothing. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- The origin router, `edge0_0`. -/
def origin : Nat := 12

/-! ## Checks -/

/-- `FromOrigin`, by computation. -/
def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

/-- The import policy of a session with a peer outside the network starts by refusing the
networks of a route-filter list that contains the destination. -/
def rejectsB (c : Configuration) (s : Bgp.Session) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some pol =>
    match pol.statements.toList with
    | [.ifThen (.matchPrefixSet (.named n)) ts _] =>
      (match ts.toList with
        | [.traceable inner] =>
          (match inner.toList with
            | [.static .returnFalse] => true
            | _ => false)
        | _ => false) &&
      (match c.routeFilterLists.find? n with
        | some l => l.permits dst
        | none => false)
    | _ => false
  | none => false

/-- What the BGP RIB can select (`Kind`). -/
def kindB (y : Route) : Bool := y.nonRouting || y.protocol == .bgp || y.protocol == .ibgp

/-- A connected route of router `r` covers the address `nh`. -/
def coversB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && c.network == Prefix.make nh c.network.len

/-- Over link `l` of router `v`, every route for the destination its neighbor may hold is
exported, imported, and has a next hop that a connected route of `v` covers. -/
def linkB (v : Router) (l : BgpLink) : Bool :=
  let k := network.routers[l.sender]!
  (U l.sender).all fun x => !blk x.network || !kindB x ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) =>
      match Bgp.importRoute v.config l.session e with
      | .ok (some z) => blk z.network && match z.nextHop with
        | .ip nh => coversB v nh
        | _ => false
      | _ => false
    | _ => false

/-- The CB-edges: every link into a router other than the origin that passes `linkB`. -/
def edgeList : List (Nat × Nat) :=
  (List.range 20).flatMap fun v =>
    if v == origin then [] else
    (network.routers[v]!.bgpLinks.toList.filter (linkB network.routers[v]!)).map (·.sender, v)

/-- Facts about each router's BGP process. -/
def bgpB (r : Router) : Bool :=
  match r.bgp with
  | some p => r.announcements.isEmpty && p.aggregates.isEmpty &&
      !(Bgp.ribSettings p).multipath && r.config.exportBgpFromBgpRib &&
      r.bgpLinks.all fun l => !l.session.reverse.additionalPaths && l.sender < 20
  | none => false

/-- The routes each router may hold for the destination are originated by `edge0_0`; those of
the other routers are routing routes; those of `edge0_0` that the BGP RIB can select are its
own. -/
def uB (i : Nat) : Bool :=
  (U i).all fun y => !blk y.network || (fromOriginB y &&
    (if i == origin then !kindB y || (y.bgp.map (·.receivedFrom)) == some .self
     else !y.nonRouting))

/-- `edge0_0` originates the destination from the routing routes for it in its main RIB. -/
def originB (r : Router) : Bool :=
  r.base.any (fun c => c.network == dst && !c.nonRouting) &&
  match r.bgp with
  | some p => (U origin).all fun y => !blk y.network || y.nonRouting ||
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech y with
          | .ok (some z) => blk z.network
          | _ => false
        | none => false
  | none => false

/-- All the checks on the routers. -/
def routersB : Bool :=
  network.size == 20 && network.stepCheck &&
  (List.finRange network.size).all fun i =>
    let r := network.routers[i]
    r.index == i.val && network.blockRouterCheck blk U menu r && fwdRouterB r &&
    r.externalPeers.all (fun e => rejectsB r.config e.2) && bgpB r && uB i.val &&
    (i.val == origin || r.base.all (outsideB blk ·.network)) &&
    (i.val != origin || originB r)

end FatTree.Open.K4.Proof
