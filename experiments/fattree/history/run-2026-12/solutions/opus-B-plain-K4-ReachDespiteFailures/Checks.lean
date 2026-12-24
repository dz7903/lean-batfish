import experiments.fattree.runs.trial.Defs

/-!
# Facts about the network, checked by computation

Each check is a Boolean function of a router index; `native_decide` checks it for the 20
routers.
-/

namespace FatTree.Plain.K4.CB

open LeanBatfish LeanBatfish.Model

/-- The source of a route, as `evictSameSource` sees it. -/
abbrev srcKey (x : Route) : Prefix × Option ReceivedFrom × Option (Option Nat) :=
  (x.network, x.bgp.map (·.receivedFrom), x.bgp.map (·.pathId))

/-- `edge0_0`'s connected route for the destination. -/
def connRoute : Route := (U origin)[0]!

/-- A base route of `r` that resolves `nh` whatever else the main RIB holds. -/
def resolvesB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun b => !b.nonRouting && !b.nonForwarding && b.admin == 0 && b.metric == 0 &&
    b.network == Prefix.make nh b.network.len

/-- Structural facts about router `i`. -/
def shapeB (i : Nat) : Bool :=
  match network.routers[i]? with
  | none => false
  | some r =>
    r.index == i && r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.announcements.isEmpty &&
    r.config.exportBgpFromBgpRib &&
    (match r.bgp with
      | some p => !(Bgp.ribSettings p).multipath &&
          (Bgp.ribSettings p).localOriginationTieBreaker == .noPreference && p.aggregates.isEmpty
      | none => false) &&
    r.bgpLinks.all (fun l => decide (l.sender < 20) && l.sender != i &&
      !l.session.reverse.additionalPaths && resolvesB r l.session.remoteIp) &&
    r.bgpLinks.all (fun l => r.bgpLinks.all fun l' =>
      l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender) &&
    network.blockRouterCheck blk U menu r

/-- Good routes beat the others. -/
def domB (i : Nat) : Bool :=
  (U i).all fun c => !blk c.network || (G i).contains c ||
    (G i).all fun s => decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0)

/-- At a router other than the origin: no route for `dst` is originated, and the good routes
tie in the main RIB. -/
def transitB (i : Nat) : Bool :=
  match network.routers[i]? with
  | none => false
  | some r =>
    r.base.all (outsideB blk ·.network) && (U i).all (·.isBgpRoute) &&
    (G i).all (fun y => !y.nonRouting && (G i).all fun b =>
      !Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference b))

/-- What router `i` receives: routes over link `l` come from `l`'s remote address, and over a
link from a router one step closer, the converged routes give good routes, and a good route of
the sender gives a good route. -/
def linksB (i : Nat) : Bool :=
  match network.routers[i]? with
  | none => false
  | some r => r.bgpLinks.all fun l =>
    (recvFrom network r l (U l.sender)).all
      (fun y => y.bgp.map (·.receivedFrom) == some (.ip l.session.remoteIp)) &&
    (dist l.sender + 1 != dist i ||
      ((recvFrom network r l (Gm l.sender)).all (G i).contains &&
       match network.routers[l.sender]? with
       | none => false
       | some k => (G l.sender).all fun x =>
          match Bgp.exportRoute k.config l.session.reverse x with
          | .ok (some e) => match Bgp.importRoute r.config l.session e with
            | .ok (some z) => (G i).contains z && z.nextHop == .ip l.session.remoteIp
            | _ => false
          | _ => false))

/-- The origin `edge0_0`: it originates a good route from its connected route, whatever it
originates for `dst` has the source of good routes only, and its good routes are its own. -/
def originB : Bool :=
  match network.routers[origin]? with
  | none => false
  | some r =>
    connRoute ∈ r.base && blk connRoute.network && !connRoute.nonRouting &&
    connRoute.admin == 0 && connRoute.metric == 0 &&
    (G origin).all (fun x => x.bgp.map (·.receivedFrom) == some .self) &&
    match r.bgp with
    | none => false
    | some p =>
      (bgpOrigination r.config p).any (fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech connRoute with
          | .ok (some y) => blk y.network
          | _ => false
        | none => false) &&
      (bgpOrigination r.config p).all (fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (U origin).all fun x =>
          match Bgp.redistribute r.config p pol mech x with
          | .ok (some y) => !blk y.network ||
              (U origin).all fun y' => srcKey y' != srcKey y || (G origin).contains y'
          | _ => true
        | none => true)

theorem shape_ok : (List.range 20).all shapeB = true := by native_decide
theorem dom_ok : (List.range 20).all domB = true := by native_decide
theorem transit_ok : ((List.range 20).filter (· != origin)).all transitB = true := by native_decide
theorem links_ok : (List.range 20).all linksB = true := by native_decide
theorem origin_ok : originB = true := by native_decide
theorem stepCheck_ok : network.stepCheck = true := by native_decide

end FatTree.Plain.K4.CB
