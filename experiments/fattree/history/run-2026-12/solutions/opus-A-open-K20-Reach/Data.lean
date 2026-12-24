import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOrigin
import LeanBatfishLib

/-!
# Computed data for the proof

The routes each router may ever hold for the destination (`Utab`), and the upstream neighbor
and depth of each router in the propagation of the destination (`upTab`, `depthTab`).
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def addNew (acc ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- What a router may hold for the destination, after one more round. -/
def grow (U : Array (Array Route)) (r : Router) : Array Route :=
  let own := U.getD r.index #[]
  let base := r.base.filter (blk ·.network)
  let redist := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => own.flatMap fun x =>
            if blk x.network then optR (Bgp.redistribute r.config p pol mech x) else #[]
        | none => #[]
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l => match network.routers[l.sender]? with
    | some k => (U.getD l.sender #[]).flatMap fun x =>
        if blk x.network then
          let s := l.session.reverse
          let imp : EvalM (Option Route) → Array Route := fun e => match e with
            | .ok (some y) => optR (Bgp.importRoute r.config l.session y)
            | _ => #[]
          imp (Bgp.exportRoute k.config s x) ++
            (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?))
        else #[]
    | none => #[]
  addNew own (base ++ redist ++ recv)

def growAll (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.map (grow U)

def iterU : Nat → Array (Array Route)
  | 0 => Array.replicate network.size #[]
  | n + 1 => growAll (iterU n)

/-- The routes each router may hold for the destination. -/
def Utab : Array (Array Route) := iterU 8

def U (i : Nat) : Array Route := Utab.getD i #[]

/-- The index of `edge0_0`. -/
def origin : Nat := 300

def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

/-- A connected route of `r` covers `nh`. -/
def connB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && !c.nonForwarding && c.admin == 0 && c.metric == 0 &&
    c.network == Prefix.make nh c.network.len

/-- A route of protocol BGP or iBGP: what a BGP RIB holds. -/
def bgpProtoB (x : Route) : Bool := x.protocol == .bgp || x.protocol == .ibgp

/-- Every BGP route of `U` the sender of `l` may select for the destination reaches `r` over
`l`. -/
def propB (N : Network) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    l.session.reverse.advertiseInactive && !l.session.reverse.additionalPaths && k.bgp.isSome &&
    (U l.sender).all fun x => !blk x.network || !bgpProtoB x ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => match z.nextHop with
          | .ip nh => connB r nh
          | _ => true
        | _ => false
      | _ => false

def INF : Nat := 1000

def propTab : Array (Array Bool) := network.routers.map fun r => r.bgpLinks.map (propB network r)

def depthStep (d : Array Nat) : Array Nat :=
  network.routers.mapIdx fun i r =>
    if r.index == origin then 0 else
    let ps := propTab.getD i #[]
    (r.bgpLinks.zip ps).foldl (fun m (l, b) => if b then min m (d.getD l.sender INF + 1) else m)
      (d.getD r.index INF)

def depthIter : Nat → Array Nat
  | 0 => Array.replicate network.size INF
  | n + 1 => depthStep (depthIter n)

def depthTab : Array Nat := depthIter 7

def depth (i : Nat) : Nat := depthTab.getD i INF

def liveB (N : Network) (r : Router) : Bool :=
  r.index == origin || r.bgpLinks.any fun l => decide (depth l.sender < depth r.index) && propB N r l

/-- No announcements and no aggregates: every BGP candidate is redistributed or imported. -/
def plainB (r : Router) : Bool :=
  r.announcements.isEmpty && match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false

def originB (N : Network) : Bool :=
  match N.routers[origin]? with
  | none => false
  | some r => match r.bgp with
    | none => false
    | some p => r.base.any fun c => blk c.network && !c.nonRouting && c.admin == 0 &&
        c.metric == 0 && (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech c with
            | .ok (some y) => blk y.network
            | _ => false
          | none => false

def wanShape (st : Array Statement) : Bool :=
  match st.toList with
  | [.ifThen (.matchPrefixSet (.named n)) ts _] => n == "INTERNAL" &&
      match ts.toList with
      | [.traceable inner] => match inner.toList with
        | [.static .returnFalse] => true
        | _ => false
      | _ => false
  | _ => false

def wanB (r : Router) : Bool :=
  r.externalPeers.all fun (_, s) =>
    match s.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some P => wanShape P.statements &&
        match r.config.routeFilterLists.find? "INTERNAL" with
        | some L => L.permits FatTree.dst
        | none => false
    | none => false

/-- All the checks. -/
def allB : Bool :=
  network.size == 500 &&
  network.stepCheck &&
  (network.routers.all fun r => network.blockRouterCheck blk U (fun _ _ => #[]) r) &&
  (Utab.all fun us => us.all fun x => !blk x.network || fromOriginB x) &&
  network.routers.all (liveB network) &&
  network.routers.all plainB &&
  originB network &&
  network.routers.all wanB &&
  (List.range network.size).all fun i => (network.routers[i]?.map (·.index)) == some i

end FatTree.Open.K20.Trial
