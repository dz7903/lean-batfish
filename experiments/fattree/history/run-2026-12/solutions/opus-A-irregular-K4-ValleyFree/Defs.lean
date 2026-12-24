import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-! Computed over-approximations of the routes each router may hold for a block of prefixes. -/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model

def optList : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addAll (acc ys : Array Route) : Array Route :=
  ys.foldl (fun acc r => if acc.contains r then acc else acc.push r) acc

/-- What router `r` may get in the block, given what every router may hold (`U`). -/
def gain (N : Network) (block : Prefix → Bool) (U : Array (Array Route)) (r : Router) :
    Array Route :=
  let mine := U.getD r.index #[]
  let base := r.base.filter (block ·.network)
  let orig : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (mine.filter (block ·.network)).flatMap fun x =>
            optList (Bgp.redistribute r.config p pol mech x)
        | none => #[]
    | none => #[]
  let recv : Array Route := r.bgpLinks.flatMap fun l =>
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      ((U.getD l.sender #[]).filter (block ·.network)).flatMap fun x =>
        let e1 := optList (Bgp.exportRoute k.config s x)
        let e2 := if x.isBgpRoute then #[] else optList (Bgp.exportMainRibRoute k.config s x fun g =>
          (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
            gr.attributePolicy.bind k.config.routingPolicies.find?)
        (e1 ++ e2).flatMap fun y => optList (Bgp.importRoute r.config l.session y)
    | none => #[]
  addAll mine (base ++ orig ++ recv)

def iterU (N : Network) (block : Prefix → Bool) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => let U := iterU N block n; N.routers.map (gain N block U)

/-! ## The blocks and the checks, for this network -/

/-- The test of a step that must produce a route. -/
def okSome (m : EvalM (Option Route)) (f : Route → Bool) : Bool :=
  match m with
  | .ok (some y) => f y
  | _ => false

/-- The test of a step that may produce a route. -/
def okSomeT (m : EvalM (Option Route)) (f : Route → Bool) : Bool :=
  match m with
  | .ok (some y) => f y
  | _ => true

def blk (p : Prefix) : Bool := p == FatTree.dst
def blk2 (p : Prefix) : Bool := p.len.val == 31

def UArr : Array (Array Route) := iterU network blk 10
def U2Arr : Array (Array Route) := iterU network blk2 10
def U (k : Nat) : Array Route := UArr.getD k #[]
def U2 (k : Nat) : Array Route := U2Arr.getD k #[]
def menu : Nat → Ip → Array Route := fun _ _ => #[]

def blockCheck : Bool :=
  network.routers.all (network.blockRouterCheck blk U menu) &&
  network.routers.all (network.blockRouterCheck blk2 U2 menu)

def indexCheck : Bool := (List.finRange network.size).all fun i => network.routers[i].index == i.val

/-- The level of each router: its distance from the origin `edge0_0` (index 12) in the tree of
parents used for liveness. -/
def lvl : Array Nat := #[1,1,3,3,3,3,3,3,2,2,2,2,0,2,4,4,4,4,4,4]
def origin : Nat := 12

def nhOk (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.bgpLinks.any (·.session.remoteIp == nh)
  | _ => false

/-- Every route the sender of link `l` of `r` may hold for the destination reaches `r` as a
candidate for the destination, with a next hop on one of `r`'s links. -/
def linkCheck (r : Router) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some k =>
    k.bgp.isSome && l.session.reverse.advertiseInactive && !l.session.reverse.additionalPaths &&
    (U l.sender).all fun b => b.network != FatTree.dst || b.bgp.isNone ||
      okSome (Bgp.exportRoute k.config l.session.reverse b) fun e =>
        okSome (Bgp.importRoute r.config l.session e) fun z => z.network == FatTree.dst && nhOk r z

def parentOk (r : Router) (l : BgpLink) : Bool :=
  lvl.getD l.sender 0 < lvl.getD r.index 0 && linkCheck r l

def parentCheck : Bool :=
  network.routers.all fun r => r.index == origin || r.bgpLinks.any (parentOk r)

/-- Every link of a router has a connected route for the neighbor's address, and the routes of
`/31` prefixes are forwarding. -/
def connCheck : Bool :=
  network.routers.all fun r => r.bgp.isSome &&
    (r.bgpLinks.all fun l => r.base.any fun c => c.nonRouting == false &&
      c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩) &&
    (U2 r.index).all fun y => blk2 y.network == false || y.nonForwarding == false

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfCheck : Bool :=
  (List.finRange network.size).all fun i => (U i.val).all fun r => r.network != FatTree.dst ||
    match FatTree.pathTiers network i r with
    | some l => upDownB l
    | none => false

/-- Away from the origin, the routes for the destination are BGP routes. -/
def bgpCheck : Bool :=
  (List.range network.size).all fun i => i == origin ||
    (U i).all fun b => b.network != FatTree.dst || b.bgp.isSome

def hlocB (st : Bgp.RibSettings) (a b : Route) : Bool :=
  !(st.localOriginationTieBreaker != .noPreference &&
      (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
      (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)

def originRouter : Router := network.routers.getD origin default

def originP : BgpProcess := originRouter.bgp.getD default
def originCfg : Configuration := originRouter.config
def originPol : RoutingPolicy :=
  (originP.redistributionPolicy.bind originCfg.routingPolicies.find?).getD default
def dsts : Array Route := (U origin).filter (·.network == FatTree.dst)

def originCheck : Bool :=
  originRouter.index == origin && originCfg.exportBgpFromBgpRib &&
  originRouter.base.any (fun c => c.network == FatTree.dst && c.admin == 0 && c.metric == 0 &&
    c.nonRouting == false) &&
  originRouter.bgp.isSome &&
  (originP.redistributionPolicy.bind originCfg.routingPolicies.find?).isSome &&
  (dsts.all fun m => m.admin != 0 || m.metric != 0 ||
    okSome (Bgp.redistribute originCfg originP originPol .redistribute m) fun y => y.bgp.isSome) &&
  (bgpOrigination originCfg originP).all (fun nm =>
    ((nm.1.bind originCfg.routingPolicies.find?).map fun pol => dsts.all fun m =>
      okSomeT (Bgp.redistribute originCfg originP pol nm.2 m) fun y => y.bgp.isSome).getD true) &&
  dsts.all fun c => c.bgp.isSome || dsts.all fun s => s.bgp.isNone ||
    (hlocB (Bgp.ribSettings originP) c s && hlocB (Bgp.ribSettings originP) s c &&
      decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0))

end FatTree.Irregular.K4.Sol
