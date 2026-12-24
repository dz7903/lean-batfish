import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import LeanBatfishLib

/-!
# Computed data for the proof of `FatTree.Plain.K4.valley_free`

* `U1 v`: every route for the destination router `v` can ever hold (the block invariant).
* `dist v`: the BGP hop distance from `edge0_0` (router 12).
* `G v`: the routes for the destination of `U1 v` with an AS path of length `dist v` (all of
  `U1 12` at `edge0_0`); `B v`: the best paths `v` may select once converged.
* Checks (`Bool`) evaluated by `native_decide` in `Checks.lean`.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def optR : EvalM (Option Route) → List Route
  | .ok (some y) => [y]
  | _ => []

/-- Routes `r` originates from routes `xs` of its main RIB. -/
def originate (r : Router) (xs : List Route) : List Route :=
  match r.bgp with
  | none => []
  | some p =>
    (bgpOrigination r.config p).flatMap fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | none => []
      | some pol => xs.flatMap fun x => optR (Bgp.redistribute r.config p pol mech x)

/-- The attribute policy lookup `exportMainRibRoute` gets in `exports`. -/
def genPol (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `k` may send over session `s` of route `x`. -/
def sendsOf (k : Router) (s : Bgp.Session) (x : Route) : List Route :=
  optR (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then [] else optR (Bgp.exportMainRibRoute k.config s x (genPol k)))

/-- The (router, route) pairs reached from route `x` at router `k`. -/
def spread (N : Network) : Nat → Nat → Route → List (Nat × Route)
  | 0, _, _ => []
  | fuel + 1, k, x =>
    match N.routers[k]? with
    | none => []
    | some kr =>
      N.routers.toList.flatMap fun r =>
        r.bgpLinks.toList.flatMap fun l =>
          if l.sender == k then
            (sendsOf kr l.session.reverse x).flatMap fun e =>
              (optR (Bgp.importRoute r.config l.session e)).flatMap fun z =>
                (r.index, z) :: spread N fuel r.index z
          else []

def pairs1 : List (Nat × Route) :=
  network.routers.toList.flatMap fun r =>
    let b := (r.base.filter (blk ·.network)).toList
    let o := originate r b
    b.map (r.index, ·) ++ o.map (r.index, ·) ++
      (b ++ o).flatMap (spread network 25 r.index)

def U1tab : Array (Array Route) :=
  let ps := pairs1
  (Array.range network.size).map fun v =>
    (ps.filterMap fun (w, x) => if w == v then some x else none).toArray

def U1 (v : Nat) : Array Route := U1tab.getD v #[]

/-- Hop distances from router 12, by relaxation. -/
def distTab : Array Nat :=
  let step (d : Array Nat) : Array Nat :=
    (Array.range network.size).map fun v =>
      if v == 12 then 0 else
      ((network.routers[v]?.map (·.bgpLinks)).getD #[]).foldl
        (fun m l => min m (d.getD l.sender 1000 + 1)) (d.getD v 1000)
  (List.range 25).foldl (fun d _ => step d) (Array.replicate network.size 1000)

def dist (v : Nat) : Nat := distTab.getD v 1000

def asLen (r : Route) : Nat := (r.bgp.getD {}).asPath.length

def Gtab : Array (Array Route) :=
  (Array.range network.size).map fun v =>
    if v == 12 then U1 v else (U1 v).filter fun r => r.network == FatTree.dst && asLen r == dist v

def G (v : Nat) : Array Route := Gtab.getD v #[]

def Btab : Array (Array Route) :=
  (Array.range network.size).map fun v =>
    if v == 12 then (U1 v).filter (·.isBgpRoute) else G v

def B (v : Nat) : Array Route := Btab.getD v #[]

/-- The next hops router `v` must resolve: the addresses of its BGP neighbors. -/
def NH (v : Nat) : List Ip :=
  ((network.routers[v]?).map fun r => r.bgpLinks.toList.map (·.session.remoteIp)).getD []

/-- The routes of `U1 v` that do not come over the link `l`. -/
def Uoth (v : Nat) (l : BgpLink) : Array Route :=
  (U1 v).filter fun y => y.bgp.map (·.receivedFrom) != some (.ip l.session.remoteIp)

def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Checks -/

def indexCheck : Bool :=
  (List.range network.size).all fun i =>
    (network.routers[i]?.map (·.index)) == some i

def blockCheck : Bool := network.routers.all (network.blockRouterCheck blk U1 menu0)

def fwdCheck : Bool := network.routers.all fwdRouterB

/-- Every router runs BGP without multipath, announcements or aggregates. -/
def bgpCheck : Bool := network.routers.all fun r =>
  r.announcements.isEmpty &&
  match r.bgp with
  | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
  | none => false

/-- The best path at `u` crosses link `l` into `v` as a route of `G v` coming over `l`, whose
next hop `v` must resolve. -/
def crossCheck (v : Nat) (cv : Configuration) (l : BgpLink) (k : Router) : Bool :=
  (B l.sender).all fun r =>
    match Bgp.exportRoute k.config l.session.reverse r with
    | .ok (some e) =>
      match Bgp.importRoute cv l.session e with
      | .ok (some z) =>
        (G v).contains z && z.network == FatTree.dst &&
          z.bgp.map (·.receivedFrom) == some (.ip l.session.remoteIp) &&
          (match z.nextHop with
            | .ip nh => (NH v).contains nh
            | _ => false)
      | _ => false
    | _ => false

/-- The checks of the CB-edge over link `l` into router `v`. -/
def edgeCheck (v : Nat) (l : BgpLink) : Bool :=
  match network.routers[v]?, network.routers[l.sender]? with
  | some r, some k =>
    crossCheck v r.config l k &&
    r.bgpLinks.all fun l' =>
      match network.routers[l'.sender]? with
      | some k' =>
        !l'.session.reverse.additionalPaths &&
        l'.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
        (if l'.sender == l.sender then
          inU blk (G l.sender) (sendFitsB blk (G v) k' l'.session.reverse r.config l'.session)
        else
          inU blk (U1 l'.sender) (sendFitsB blk (Uoth v l) k' l'.session.reverse r.config l'.session))
      | none => false
  | _, _ => false

/-- At every router but 12: the routes of `U1 v` are BGP routes and none is locally
originated; the shortest ones beat the others; those are routing routes; best paths may be
selected among `G`. -/
def routerCheck (v : Nat) : Bool :=
  (U1 v).all (fun x => x.isBgpRoute && !(x.bgp.getD {}).isTrackableLocal) &&
  (G v).all (fun s => !s.nonRouting && s.network == FatTree.dst) &&
  (U1 v).all fun c => (G v).contains c ||
    (G v).all fun s => decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0)

def edgeLinksCheck : Bool :=
  (List.range network.size).all fun v =>
    v == 12 ||
      (routerCheck v && B v == G v &&
        ((network.routers[v]?.map (·.base)).getD #[]).all (outsideB blk ·.network) &&
        ((network.routers[v]?.map (·.bgpLinks)).getD #[]).all fun l =>
          dist l.sender + 1 != dist v || edgeCheck v l)

/-- Every router other than 12 is linked to one closer to 12. -/
def hasParentCheck : Bool :=
  (List.range network.size).all fun v =>
    v == 12 || ((network.routers[v]?.map (·.bgpLinks)).getD #[]).any fun l =>
      dist l.sender + 1 == dist v && l.sender < network.size

/-- Every next hop resolves through a connected /31. -/
def nhCheck : Bool :=
  (List.range network.size).all fun v =>
    (NH v).all fun nh => ((network.routers[v]?.map (·.base)).getD #[]).any fun b =>
      !b.nonRouting && b.network == Prefix.make nh ⟨31, by decide⟩

/-- The route `edge0_0` holds: its connected route `c0` and the route it originates `R0`. -/
def c0 : Route := (U1 12).getD 0 default
def R0 : Route := (U1 12).getD 1 default

def originU : Bool := U1 12 == #[c0, R0]

def originRoutes : Bool :=
  c0.network == FatTree.dst && !c0.nonRouting && !c0.isBgpRoute &&
  R0.network == FatTree.dst && R0.isBgpRoute && R0.nonRouting &&
  R0.bgp.map (·.receivedFrom) == some .self && sourceKey R0 != sourceKey c0

def originSets : Bool := B 12 == #[R0] && G 12 == U1 12

def originRouter : Bool :=
  (network.routers[12]?.map (·.config.exportBgpFromBgpRib)) == some true &&
  (network.routers[12]?.map (·.base.contains c0)) == some true

/-- At router 12 (BGP process `p`), the routes originated from `c0` are `R0`, there is one,
and `R0` beats `c0`. -/
def originRedist (r : Router) (p : BgpProcess) : Bool :=
  (bgpOrigination r.config p).all (fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol mech c0 with
      | .ok (some y) => y == R0
      | .ok none => true
      | _ => false
    | none => true) &&
  (bgpOrigination r.config p).any (fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol mech c0 with
      | .ok (some _) => true
      | _ => false
    | none => false) &&
  let st := Bgp.ribSettings p
  let la := c0.bgp.getD {}
  let ra := R0.bgp.getD {}
  !(st.localOriginationTieBreaker != .noPreference && la.originMechanism != ra.originMechanism &&
    la.isTrackableLocal && ra.isTrackableLocal) &&
  !(st.localOriginationTieBreaker != .noPreference && ra.originMechanism != la.originMechanism &&
    ra.isTrackableLocal && la.isTrackableLocal) &&
  decide (Bgp.prefCmp c0 R0 < 0) && decide (Bgp.prefCmp R0 c0 > 0)

def originRedistCheck : Bool :=
  match network.routers[12]? with
  | some r => match r.bgp with
    | some p => originRedist r p
    | none => false
  | none => false

/-- The tiers of a path climb, then descend. -/
def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def valleyCheck : Bool :=
  (List.finRange network.size).all fun i =>
    FatTree.tier (FatTree.hostOf network i) != some 0 ||
      (B i.val).all fun r => match FatTree.pathTiers network i r with
        | some l => upDownB l
        | none => false

/-! ## The CB-graph's shape -/

/-- The converged predicates of a router: its next hops resolve (`conn`); it selects a
shortest route to the destination (`dst`). -/
inductive Idx
  | conn
  | dst
  deriving DecidableEq

open LeanBatfish.Theory.IndexedCBGraph in
def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  ((List.finRange network.size).filter (·.val == 12)).map
    (fun v => { router := v, own := [.conn], concl := .dst })

open LeanBatfish.Theory.IndexedCBGraph in
def edgesInto (v : Fin network.size) : List (Edge network.size Idx) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if dist l.sender + 1 == dist v.val then
        some { src := ⟨l.sender, h⟩, prem := .dst, dst := v, own := [.conn], concl := .dst }
      else none
    else none

open LeanBatfish.Theory.IndexedCBGraph in
def edges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v => if v.val == 12 then [] else edgesInto v

open LeanBatfish.Theory.IndexedCBGraph in
def connCheck : Bool := (List.finRange network.size).all fun v => connected roots edges v .dst

end FatTree.Plain.K4.Sol
