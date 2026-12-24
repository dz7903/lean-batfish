import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Computed data for the proof of `FatTree.Irregular.K12.reach`

`U i`: the routes for the destination that router `i` can ever hold, computed as a fixpoint
of what the routers can send each other.
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == dst

def pushNew (acc : Array Route) (z : Route) : Array Route :=
  if acc.contains z then acc else acc.push z

def addImport (c : Configuration) (s : Bgp.Session) (e : EvalM (Option Route))
    (acc : Array Route) : Array Route :=
  match e with
  | .ok (some y) => match Bgp.importRoute c s y with
    | .ok (some z) => pushNew acc z
    | _ => acc
  | _ => acc

def attrOf (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of growth of router `r`'s set. -/
def grow (U : Array (Array Route)) (r : Router) : Array Route :=
  let own := U.getD r.index #[]
  let acc := r.base.foldl (fun acc x => if blk x.network then pushNew acc x else acc) own
  let acc := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := acc) fun acc (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => own.foldl (init := acc) fun acc x =>
        if blk x.network then
          match Bgp.redistribute r.config p pol mech x with
          | .ok (some y) => pushNew acc y
          | _ => acc
        else acc
      | none => acc
    | none => acc
  r.bgpLinks.foldl (init := acc) fun acc l =>
    match network.routers[l.sender]? with
    | none => acc
    | some k => (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
      if blk x.network then
        let acc := addImport r.config l.session (Bgp.exportRoute k.config l.session.reverse x) acc
        if x.isBgpRoute then acc
        else addImport r.config l.session
          (Bgp.exportMainRibRoute k.config l.session.reverse x (attrOf k)) acc
      else acc

def growAll (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.map (grow U)

def fix (U : Array (Array Route)) : Nat → Array (Array Route)
  | 0 => U
  | n + 1 => let V := growAll U; if V == U then U else fix V n

def Utab : Array (Array Route) := fix (Array.replicate network.size #[]) 30

def U (i : Nat) : Array Route := Utab.getD i #[]

end FatTree.Irregular.K12.Sol

/-! ## The checks, for any network `N` and sets `U` -/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- The next hop of an imported route resolves with a base route of `r`. -/
def nhOk (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate ||
      r.base.any fun b => !b.nonRouting && !b.nonForwarding && b.network == Prefix.make nh b.network.len
  | _ => true

/-- Route `u` of `k` is sent to `r` over `l`, imported, with a next hop that resolves. -/
def sendOk (r k : Router) (l : BgpLink) (u : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse u with
  | .ok (some e) => match Bgp.importRoute r.config l.session e with
    | .ok (some z) => nhOk r z
    | _ => false
  | _ => false

/-- Every BGP route for the destination router `l.sender` may hold is sent to `r` over `l`,
imported, with a next hop that resolves. -/
def linkOk (N : Network) (U : Nat → Array Route) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k => (U l.sender).all fun u => !blk u.network ||
      !(u.protocol == .bgp || u.protocol == .ibgp) || sendOk r k l u
  | none => false

/-- Every router other than the root has a neighbor of a lower level whose link passes. -/
def treeCheck (N : Network) (U : Nat → Array Route) (L : Array Nat) (root : Nat) : Bool :=
  N.routers.all fun r =>
    r.index == root || (r.bgpLinks.any fun l =>
      linkOk N U r l && decide (L.getD l.sender 1000 < L.getD r.index 1000))

/-- The checks on every router. -/
def routerFacts (N : Network) (U : Nat → Array Route) (r : Router) : Bool :=
  N.blockRouterCheck blk U (fun _ _ => #[]) r && fwdRouterB r &&
  r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false) &&
  r.bgpLinks.all fun l => l.session.reverse.advertiseInactive &&
    !l.session.reverse.additionalPaths && decide (l.sender < N.size)

def indexFacts (N : Network) : Bool := (List.range N.size).all fun i => (N.routers[i]!).index == i

/-- The redistribution of `u` by a `network` statement gives a route. -/
def redistOk (r : Router) (p : BgpProcess) (pol : RoutingPolicy) (u : Route) : Bool :=
  match Bgp.redistribute r.config p pol .redistribute u with
  | .ok (some _) => true
  | _ => false

/-- The check on the router that originates the destination. -/
def rootRouterOk (U : Nat → Array Route) (root : Nat) (r : Router) : Bool :=
  r.index == root && r.config.exportBgpFromBgpRib &&
  r.base.any (fun b => b.network == dst && !b.nonRouting) &&
  match r.bgp with
  | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
    | some pol => (U r.index).all fun u => !blk u.network || u.nonRouting || redistOk r p pol u
    | none => false
  | none => false

/-! ## The levels of a spanning tree, computed for the fat tree -/

def root : Nat := 108

def lvlStep (L : Array Nat) : Array Nat :=
  network.routers.mapIdx fun i r =>
    if i == root then 0 else
    r.bgpLinks.foldl (init := L.getD i 1000) fun m l =>
      if linkOk network U r l then min m (L.getD l.sender 1000 + 1) else m

def lvlFix (L : Array Nat) : Nat → Array Nat
  | 0 => L
  | n + 1 => let V := lvlStep L; if V == L then L else lvlFix V n

def lvl : Array Nat := lvlFix (Array.replicate network.size 1000) 20

end FatTree.Irregular.K12.Sol
