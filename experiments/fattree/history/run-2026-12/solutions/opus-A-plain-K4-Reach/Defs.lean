import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# The finite universes of routes for the destination, and computed checks

`U i` is every route for `dst` router `i` can ever hold (main RIB, BGP RIB): the closure of
the origin's connected route under redistribution, export and import. `dd i` is the BFS
distance of router `i` from `edge0_0` (index 12).
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model FatTree

abbrev N : Network := FatTree.Plain.K4.network

def blk (p : Prefix) : Bool := p == dst

def okSome : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then #[y] else #[]
  | _ => #[]

def genPol (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- The routes router `r` gets from the frontier `F`. -/
def grow (F : Array (Array Route)) (r : Router) : Array Route :=
  let own : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => F[r.index]!.flatMap fun x => okSome (Bgp.redistribute r.config p pol mech x)
        | none => #[]
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l =>
    match N.routers[l.sender]? with
    | some k => F[l.sender]!.flatMap fun x =>
        let s := l.session.reverse
        let es := (match Bgp.exportRoute k.config s x with | .ok (some e) => #[e] | _ => #[]) ++
          (if x.isBgpRoute then #[] else
            match Bgp.exportMainRibRoute k.config s x (genPol k) with
            | .ok (some e) => #[e] | _ => #[])
        es.flatMap fun e => okSome (Bgp.importRoute r.config l.session e)
    | none => #[]
  own ++ recv

def closure : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | n+1, U, F =>
    let G := N.routers.map fun r => grow F r
    if G.all (·.isEmpty) then U else
    closure n (Array.ofFn (n := U.size) fun i => U[i] ++ G[i.val]!) G

def U0 : Array (Array Route) := N.routers.map fun r => r.base.filter (blk ·.network)
def Uall : Array (Array Route) := closure 40 U0 U0
def U (i : Nat) : Array Route := Uall[i]!

def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- Distance from `edge0_0`. -/
def dd (i : Nat) : Nat := [1,1,3,3,3,3,3,3,2,2,2,2,0,2,4,4,4,4,4,4].getD i 0

def plen (r : Route) : Nat := (r.bgp.getD {}).asPath.length

def bnd (i : Nat) (r : Route) : Bool := i == 12 || decide (plen r ≤ dd i)

def trk (x : Route) : Bool := (x.bgp.getD {}).isTrackableLocal

def baseRes (j : Nat) (nh : Ip) : Bool :=
  N.routers[j]!.base.any fun c => !c.nonRouting && !c.nonForwarding && c.admin == 0 &&
    c.metric == 0 && c.network == Prefix.make nh c.network.len

/-- Over link `l` into `j`, a selectable route of the sender gets through and resolves. -/
def liveLink (j : Nat) (l : BgpLink) : Bool :=
  let k := N.routers[l.sender]!
  (U l.sender).all fun x => !(blk x.network && bnd l.sender x && x.isBgpRoute) ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) => match Bgp.importRoute N.routers[j]!.config l.session e with
      | .ok (some z) => match z.nextHop with
        | .ip nh => baseRes j nh
        | _ => false
      | _ => false
    | _ => false

def impLen (j : Nat) (l : BgpLink) : EvalM (Option Route) → Bool
  | .ok (some e) => match Bgp.importRoute N.routers[j]!.config l.session e with
    | .ok (some z) => decide (plen z ≤ dd j)
    | _ => true
  | _ => true

/-- Over link `l` into `j`, whatever the sender sends of its bounded routes is short at `j`. -/
def shortLink (j : Nat) (l : BgpLink) : Bool :=
  let k := N.routers[l.sender]!
  (U l.sender).all fun x => !(blk x.network && bnd l.sender x) ||
    (impLen j l (Bgp.exportRoute k.config l.session.reverse x) &&
      (x.isBgpRoute || impLen j l (Bgp.exportMainRibRoute k.config l.session.reverse x (genPol k))))

def dominance (j : Nat) : Bool :=
  let S := (U j).filter fun s => blk s.network && decide (plen s ≤ dd j)
  (U j).all fun c => !(blk c.network && decide (dd j < plen c)) ||
    S.all fun s => decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0) && !trk c && !trk s

/-- The checks on a router other than `edge0_0`. -/
def chkOther (j : Nat) : Bool :=
  let r := N.routers[j]!
  r.base.all (outsideB blk ·.network) &&
  r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  (U j).all (fun y => !blk y.network ||
    (y.isBgpRoute && !y.nonRouting && y.admin == 20 && y.metric == 0)) &&
  r.bgpLinks.all (fun l => (l.session.localEnd.af.importPolicy.bind r.config.routingPolicies.find?).isNone) &&
  r.bgpLinks.all (fun l => r.bgpLinks.all fun l' =>
    l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender) &&
  r.bgpLinks.any (fun l => dd l.sender + 1 == dd j && decide (l.sender < 20) &&
    liveLink j l && shortLink j l) &&
  r.bgpLinks.all (fun l => dd l.sender + 1 != dd j || shortLink j l) &&
  dominance j

def Cr : Route := (N.routers[12]!.base.filter (blk ·.network))[0]!
def Lr : Route := ((U 12).filter (·.isBgpRoute))[0]!

def sourceKeyB (x : Route) := (x.network, x.bgp.map (·.receivedFrom), x.bgp.map (·.pathId))

def hlocB (st : Bgp.RibSettings) (a b : Route) : Bool :=
  !(st.localOriginationTieBreaker != .noPreference &&
      (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
      (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)

/-- The checks on `edge0_0`. -/
def chk12 : Bool :=
  let r := N.routers[12]!
  r.base.contains Cr && blk Cr.network && !Cr.nonRouting && Cr.admin == 0 && Cr.metric == 0 &&
  r.config.exportBgpFromBgpRib &&
  Lr.isBgpRoute && blk Lr.network && (Lr.bgp.map (·.receivedFrom)) == some .self &&
  (U 12).all (fun y => !blk y.network || y == Cr || y == Lr) &&
  sourceKeyB Cr != sourceKeyB Lr &&
  r.announcements.isEmpty &&
  match r.bgp with
  | some p =>
    p.aggregates.all (outsideB blk ·.network) &&
    (bgpOrigination r.config p).all (fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech Cr with
        | .ok (some y) => y == Lr
        | _ => true
      | none => true) &&
    (match p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol .redistribute Cr with
        | .ok (some y) => y == Lr
        | _ => false
      | none => false) &&
    hlocB (Bgp.ribSettings p) Cr Lr && hlocB (Bgp.ribSettings p) Lr Cr &&
    decide (Bgp.prefCmp Cr Lr < 0) && decide (Bgp.prefCmp Lr Cr > 0)
  | none => false

def chkIndex : Bool := N.size == 20 && (List.range 20).all fun i =>
  N.routers[i]!.index == i && N.routers[i]!.bgp.isSome

end FatTreeTrial
