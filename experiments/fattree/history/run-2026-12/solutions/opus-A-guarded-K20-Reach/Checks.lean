import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Computed facts about a network, for the destination `FatTree.dst`

* `closure`: for each router, a finite list of routes for the destination that contains every
  route for it the router can hold (checked by `Network.blockRouterCheck`);
* `distances`: the number of sessions from `edge0_0` along *good* links, over which every
  route for the destination the sender can hold is exported and imported;
* `allChecks`: everything the proof needs of the network, as one Boolean.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination only. -/
def blk (n : Prefix) : Bool := n == FatTree.dst

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if blk y.network && !a.contains y then a.push y else a) acc

/-- One round of the closure: what each router may originate or receive from what the routers
may hold. -/
def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let red := match r.bgp with
      | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => acc ++ cur.flatMap fun x => optR (Bgp.redistribute r.config p pol mech x)
          | none => acc
      | none => #[]
    let recv := r.bgpLinks.foldl (init := #[]) fun acc l =>
      match N.routers[l.sender]? with
      | some k => acc ++ (U.getD l.sender #[]).flatMap fun x =>
          let s := l.session.reverse
          let e1 := (optR (Bgp.exportRoute k.config s x)).flatMap fun y =>
            optR (Bgp.importRoute r.config l.session y)
          let e2 := if x.isBgpRoute then #[] else
            (optR (Bgp.exportMainRibRoute k.config s x fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?)).flatMap fun y =>
              optR (Bgp.importRoute r.config l.session y)
          e1 ++ e2
      | none => acc
    addNew cur (red ++ recv)

def fixU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U =>
    let V := stepU N U
    if V.map (·.size) == U.map (·.size) then U else fixU N n V

/-- The closure, from the routers' own routes for the destination. -/
def closure (N : Network) : Array (Array Route) :=
  fixU N 30 (N.routers.map fun r => addNew #[] r.base)

/-- A route the main RIB always keeps: distance and metric 0, routing. -/
def zeroB (b : Route) : Bool := b.admin == 0 && b.metric == 0 && !b.nonRouting

/-- Next hop `nh` resolves through one of the router's own routes. -/
def connB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun b => zeroB b && !b.nonForwarding && b.network == Prefix.make nh b.network.len

/-- Over link `l` to router `r`, every route for the destination of the sender's list is
exported and imported, and its next hop resolves through `r`'s own routes. -/
def linkB (N : Network) (U : Nat → Array Route) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k => k.bgp.isSome && !l.session.reverse.additionalPaths &&
    (U l.sender).all fun x => !blk x.network || (x.admin == 0 && !x.nonRouting) ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => match z.nextHop with
          | .ip nh => connB r nh
          | _ => true
        | _ => false
      | _ => false

/-- Distances from router `o` along good links. -/
def distStep (N : Network) (U : Nat → Array Route) (o : Nat) (d : Array Nat) : Array Nat :=
  N.routers.mapIdx fun i r =>
    if i == o then 0 else
    r.bgpLinks.foldl (init := d.getD i 1000) fun m l =>
      if linkB N U r l then min m (d.getD l.sender 1000 + 1) else m

def distances (N : Network) (U : Nat → Array Route) (o : Nat) : Array Nat :=
  (List.range 8).foldl (fun d _ => distStep N U o d) (N.routers.map fun _ => 1000)

/-- The router originating the destination keeps it, and keeps every route of its list for
export. -/
def originB (r : Router) (U : Array Route) : Bool :=
  match r.bgp with
  | none => false
  | some p =>
    r.config.keepsAdmin && r.announcements.isEmpty && p.aggregates.isEmpty &&
    r.externalPeers.isEmpty &&
    r.bgpLinks.all (fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
    r.base.any (fun c0 => blk c0.network && zeroB c0 &&
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech c0 with
          | .ok (some _) => true
          | _ => false
        | none => false) &&
    U.all fun x => !blk x.network ||
      (r.config.exportBgpFromBgpRib && (x.bgp.map (·.receivedFrom)) == some .self) ||
      (x.admin == 0 && !x.nonRouting)

/-- The checks on router `i`, given the lists `U`, the distances `dist` and the origin `o`. -/
def routerB (N : Network) (U : Nat → Array Route) (dist : Nat → Nat) (o D : Nat) (i : Nat)
    (r : Router) : Bool :=
  r.index == i && r.ospfLinks.isEmpty && r.isisLinks.isEmpty && dist i ≤ D &&
  (match r.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
  N.blockRouterCheck blk U (fun _ _ => #[]) r &&
  (if i == o then originB r (U i) else
    r.base.all (fun b => !blk b.network) &&
    (U i).all (fun x => !blk x.network || (!x.nonRouting && x.admin != 0)) &&
    r.bgpLinks.any fun l => dist l.sender + 1 == dist i && linkB N U r l)

/-- All the checks. -/
def allChecks (N : Network) (U : Nat → Array Route) (dist : Nat → Nat) (o D : Nat) : Bool :=
  N.stepCheck && (N.routers.mapIdx fun i r => routerB N U dist o D i r).all id

end Trial
