import experiments.fattree.runs.trial.Universe

/-!
# Facts about the fat tree checked by evaluation

Each check is a Boolean function of a router (or a link), evaluated on every router by
`native_decide`. They are the per-router and per-link facts the CB-graph's verification
conditions need, beyond the semantics' generic lemmas.
-/

namespace FatTree.Irregular.K4.Proof

open LeanBatfish LeanBatfish.Model FatTree

/-- No route from outside. -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- The router that originates the destination: `edge0_0`. -/
def origin : Nat := 12

/-- The next hops router `r` must resolve: the addresses of its BGP neighbors. -/
def NH (r : Router) : Array Ip := r.bgpLinks.map (·.session.remoteIp)

/-- Facts about every router: its updates keep both blocks, it runs BGP without multipath,
exports from its BGP RIB, sends no additional paths, resolves its neighbors' addresses through
its connected routes, and its main RIB keeps its connected route for the destination. -/
def routerOk (r : Router) : Bool :=
  network.blockRouterCheck blkA UA menu0 r &&
  network.blockRouterCheck blkB UB menu0 r &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.config.exportBgpFromBgpRib &&
  r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blkA ·.network) &&
    (network.routers[l.sender]?.map (·.bgp.isSome)).getD false) &&
  (NH r).all (fun ip => r.base.any fun c =>
    !c.nonRouting && blkB c.network && c.network == Prefix.make ip c.network.len) &&
  (UB r.index).all (fun y => !blkB y.network || !y.nonForwarding) &&
  r.base.all (fun c => !blkA c.network || (!c.nonRouting &&
    (UA r.index).all fun y => !blkA y.network || y.nonRouting || y == c))

/-- Facts about the routers that learn the destination: none has a route of its own for it,
and every route for it they can hold is a routing route. -/
def learnerOk (r : Router) : Bool :=
  r.index == origin ||
  (r.base.all (outsideB blkA ·.network) &&
   (UA r.index).all (fun y => !blkA y.network || !y.nonRouting))

/-- Facts about the origin: it originates the destination from its connected route, the
non-routing routes it can hold for it are its own, and it learns no route for it. -/
def originOk (r : Router) : Bool :=
  (match r.bgp with
    | some p =>
      p.aggregates.isEmpty &&
      r.base.any (fun c => blkA c.network &&
        (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech c with
            | .ok (some _) => true
            | _ => false
          | none => false)
    | none => false) &&
  r.announcements.isEmpty &&
  (UA r.index).all (fun y => !blkA y.network || !y.nonRouting ||
    (y.bgp.map (·.receivedFrom)) == some .self) &&
  r.bgpLinks.all fun l =>
    match network.routers[l.sender]? with
    | some k => inU blkA (UA l.sender) (sendFitsB blkA #[] k l.session.reverse r.config l.session)
    | none => false

/-- The route `x` of the sender can be sent. -/
def sel (u : Nat) (x : Route) : Bool := u != origin || x.nonRouting

/-- Over link `l` of router `r`, every route for the destination the sender can hold and send
is exported, imported, and has one of `r`'s neighbors as next hop. -/
def linkOk (r : Router) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | some k => (UA l.sender).all fun x => !blkA x.network || !sel l.sender x ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) => match Bgp.importRoute r.config l.session e with
      | .ok (some z) => match z.nextHop with
        | .ip nh => (NH r).contains nh
        | _ => true
      | _ => false
    | _ => false
  | none => false

theorem routers_index : network.routers.toList.zipIdx.all (fun (r, i) => r.index == i) = true := by
  native_decide

theorem routers_ok : network.routers.all routerOk = true := by native_decide

theorem learners_ok : network.routers.all learnerOk = true := by native_decide

theorem origin_lt : origin < network.size := by native_decide

theorem origin_ok : originOk network.routers[origin]! = true := by native_decide

theorem step_check : network.stepCheck = true := by native_decide

end FatTree.Irregular.K4.Proof
