import experiments.fattree.runs.trial.Closure

/-!
# The checks the proof rests on, computed
-/

namespace Trial

open LeanBatfish LeanBatfish.Model FatTree

/-- No peer outside the network. -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- A next hop that a connected (base) route of `r` covers. -/
def resolvesB (r : Router) (w : Route) : Bool :=
  match w.nextHop with
  | .ip nh => r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len
  | _ => true

/-- Every route for the destination router `l.sender` may hold, sent to `r` over `l`, gives
`r` a route for the destination whose next hop resolves. -/
def goodLink (N : Network) (A : Array (Array Route)) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k => k.bgp.isSome && !l.session.reverse.additionalPaths &&
      (A.getD l.sender #[]).all fun u => !blk u.network || (!u.nonRouting && u.admin == 0) ||
        match Bgp.exportRoute k.config l.session.reverse u with
        | .ok (some v) => match Bgp.importRoute r.config l.session v with
          | .ok (some w) => blk w.network && resolvesB r w
          | _ => false
        | _ => false
  | none => false

/-- The router that originates the destination. -/
def isRoot (r : Router) : Bool := r.base.any (blk ·.network)

/-- Distances from the root along good links, by rounds. -/
def goodSenders (N : Network) (A : Array (Array Route)) : Array (Array Nat) :=
  N.routers.map fun r => (r.bgpLinks.filter (goodLink N A r)).map (·.sender)

def depthRound (N : Network) (G : Array (Array Nat)) (d : Array Nat) : Array Nat :=
  N.routers.map fun r =>
    if isRoot r then 0 else
    (G.getD r.index #[]).foldl (init := d.getD r.index 1000) fun m j =>
      min m (d.getD j 1000 + 1)

def depths (N : Network) (A : Array (Array Route)) : Array Nat :=
  let G := goodSenders N A
  (List.range 12).foldl (fun d _ => depthRound N G d) (Array.replicate N.size 1000)

/-- What the root needs: it originates the destination from its connected route, and what
it selects for the destination is its own route. -/
def rootB (A : Array (Array Route)) (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p =>
    r.config.exportBgpFromBgpRib && r.config.keepsAdmin && r.announcements.isEmpty && p.aggregates.isEmpty &&
    r.externalPeers.isEmpty &&
    r.bgpLinks.all (fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
    r.base.any (fun b => blk b.network && !b.nonRouting) &&
    (A.getD r.index #[]).all fun u => !blk u.network ||
      ((u.bgp.map (·.receivedFrom) == some .self) || (!u.nonRouting && u.admin == 0)) &&
      (u.nonRouting || (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech u with
          | .ok (some w) => blk w.network
          | _ => false
        | none => false)

/-- What another router needs: no route of its own for the destination, a single best path
per prefix, routing routes only for the destination, and a parent closer to the root. -/
def otherB (N : Network) (A : Array (Array Route)) (d : Array Nat) (r : Router) : Bool :=
  r.base.all (outsideB blk ·.network) &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  (A.getD r.index #[]).all (fun u => !blk u.network || (!u.nonRouting && u.admin != 0)) &&
  r.bgpLinks.any fun l =>
    l.sender < N.size && d.getD l.sender 1000 < d.getD r.index 1000 && goodLink N A r l

def routerB (N : Network) (A : Array (Array Route)) (d : Array Nat) (r : Router) : Bool :=
  N.blockRouterCheck blk (fun i => A.getD i #[]) menu0 r && fwdRouterB r &&
  r.externalPeers.isEmpty &&
  (if d.getD r.index 1000 == 0 then rootB A r else otherB N A d r)

def checksWith (N : Network) (A : Array (Array Route)) : Bool :=
  let d := depths N A
  N.stepCheck && (List.range N.size).all (fun i => (N.routers.getD i default).index == i) &&
  N.routers.all (routerB N A d)

def allChecks (N : Network) : Bool := checksWith N (closure N)

end Trial
