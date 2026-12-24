import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-! Computed facts about the fat tree with 4 pods under `guarded`: the routes for the
destination each router can ever hold. -/

namespace FatTree.Guarded.K4.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- The block of the destination. -/
def blk (n : Prefix) : Bool := n == dst

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then #[y] else #[]
  | _ => #[]

def attrOf (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of the closure: what each router can derive from the routes of `U`. -/
def grow (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.mapIdx fun i r =>
    let own := U.getD i #[]
    let base := r.base.filter (blk ·.network)
    let orig := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => own.flatMap fun x =>
              if blk x.network then optRoute (Bgp.redistribute r.config p pol mech x) else #[]
          | none => #[]
      | none => #[]
    let recv := r.bgpLinks.flatMap fun l =>
      match network.routers[l.sender]? with
      | some k => (U.getD l.sender #[]).flatMap fun x =>
          if !blk x.network then #[] else
          let s := l.session.reverse
          let imp (e : EvalM (Option Route)) : Array Route := match e with
            | .ok (some y) => optRoute (Bgp.importRoute r.config l.session y)
            | _ => #[]
          imp (Bgp.exportRoute k.config s x) ++
            (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x (attrOf k)))
      | none => #[]
    dedup (own ++ base ++ orig ++ recv)

def closure : Nat → Array (Array Route)
  | 0 => Array.replicate network.size #[]
  | n + 1 => grow (closure n)

def UArr : Array (Array Route) := closure 12

/-- The routes for the destination router `i` can ever hold. -/
def U (i : Nat) : Array Route := UArr.getD i #[]

def menu : Nat → Ip → Array Route := fun _ _ => #[]

end FatTree.Guarded.K4.Sol

namespace FatTree.Guarded.K4.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- Router `k` keeps a best path `r` for export (`Router.exportPairs`). -/
def keepB (k : Router) (x : RouterState) (r : Route) : Bool :=
  (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes x.main).isActive r

/-- The routes of `U i` for the destination: the routing ones all have the same preference in
the main RIB, and the others were originated by the router itself. -/
def keyCheck (i : Nat) (r : Router) : Bool :=
  (U i).all fun a => !blk a.network ||
    (if a.nonRouting then
      (r.config.exportBgpFromBgpRib && (a.bgp.map (·.receivedFrom)) == some .self)
    else (U i).all fun b => !blk b.network || b.nonRouting ||
      Rib.mainPreference b == Rib.mainPreference a)

/-- The next hop of `z` resolves once the router's main RIB holds its base routes. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate ||
      r.base.any fun c => !c.nonRouting && c.network == Prefix.make nh c.network.len
  | _ => true

/-- Every route for the destination of the sender of `l` that it may select gets through `l`,
and its next hop resolves at `r`. -/
def linkOkB (r : Router) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths &&
  match network.routers[l.sender]? with
  | some k => k.bgp.isSome && (U l.sender).all fun x => !blk x.network ||
      !(x.protocol == .bgp || x.protocol == .ibgp) ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => blk z.network && resolvesB r z
        | _ => false
      | _ => false
  | none => false

/-- The router originates the destination from its base routes. -/
def originB (i : Nat) (r : Router) : Bool :=
  r.base.any (fun c => blk c.network && !c.nonRouting) &&
  match r.bgp with
  | some p => (U i).all fun y => !blk y.network || y.nonRouting ||
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech y with
          | .ok (some o) => blk o.network
          | _ => false
        | none => false
  | none => false

/-- The index of `edge0_0`. -/
def origin : Nat := 12

/-- Checks on each router. -/
def routerCheck (i : Nat) (r : Router) : Bool :=
  r.index == i && r.announcements.isEmpty && (r.bgp.map (·.aggregates.isEmpty)) == some true &&
    (r.bgp.map fun p => !(Bgp.ribSettings p).multipath) == some true &&
    keyCheck i r && r.bgpLinks.all (fun l => l.sender != i && l.sender < network.size)

def allCheck : Bool :=
  network.stepCheck && network.routers.all (network.blockRouterCheck blk U menu) &&
    network.routers.all fwdRouterB &&
    (List.range network.size).all (fun i => routerCheck i (network.routers.getD i default)) &&
    originB origin (network.routers.getD origin default)

/-- Link `u`–`v` failed. -/
def failedB (F : Option (Nat × Nat)) (u v : Nat) : Bool :=
  match F with
  | none => false
  | some (a, b) => (u == a && v == b) || (u == b && v == a)

/-- One round: a router becomes good when a good router sends it the destination over a link
that has not failed. -/
def goodStep (F : Option (Nat × Nat)) (g : Array Bool) : Array Bool :=
  network.routers.mapIdx fun i r => g.getD i false ||
    r.bgpLinks.any fun l => g.getD l.sender false && !failedB F l.sender i && linkOkB r l

def goodArr (F : Option (Nat × Nat)) : Nat → Array Bool
  | 0 => network.routers.mapIdx fun i _ => i == origin
  | n + 1 => goodStep F (goodArr F n)

def good (F : Option (Nat × Nat)) (n i : Nat) : Bool := (goodArr F n).getD i false

def edgesGood (F : Option (Nat × Nat)) : Bool :=
  (List.finRange network.size).all fun i => !(tier (hostOf network i) == some 0) || good F 6 i

def finalCheck : Bool :=
  edgesGood none && (List.range network.size).all fun a =>
    (network.routers.getD a default).bgpLinks.all fun l => edgesGood (some (a, l.sender))

end FatTree.Guarded.K4.Sol
