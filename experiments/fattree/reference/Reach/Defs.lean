import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Reference proofs of reachability: the CB-graph and its checks

Not given to agents.

For any fat-tree snapshot `N`, the CB-graph of the route to the destination, and the checks,
computed on `N`, that make its verification conditions hold (`Proof.lean`). The checks are
decided by `native_decide` for each fat tree.

* The invariant: every router's routes for the destination are among a finite set computed by
  saturation (`Network.blockSets`), and every route is usable for forwarding.
* Predicates (`Fact`): `conn`, the router resolves the addresses of its BGP neighbors; `orig`,
  the origin's main RIB has its connected route to the destination; `reach`, the router selects
  a route to the destination that it advertises.
* CB-roots: `conn` at every router (from its connected routes); `orig` at the origin; `reach`
  at the origin, given its `orig`.
* CB-edges: `reach` over each link `u → v` on which every route `u` may hold for the
  destination gets through (export and import) with `u` as next hop, given `v`'s `conn`.
-/

namespace FatTree.Reference

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The block of the invariant: the destination. -/
def block (p : Prefix) : Bool := decide (p = dst)

/-- No peers outside the network. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- The predicates of a router. -/
inductive Fact where
  | conn
  | orig
  | reach
  deriving DecidableEq, Repr, Hashable

variable (N : Network)

/-- The routes each router may hold for the destination, by saturation. -/
def sets : Array (Array Route) := N.blockSets block menu 64

def U (sets : Array (Array Route)) (i : Nat) : Array Route := sets[i]?.getD #[]

/-- The origin: `edge0_0`. -/
def origin? : Option (Fin N.size) := N.find? "edge0_0"

/-! ## The checks -/

/-- A neighbor's address resolves through a connected route of the router. -/
def connOk (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.base.any fun y => !y.nonRouting &&
    (List.range 33).any fun len =>
      if h : len < 33 then decide (y.network = Prefix.make l.session.remoteIp ⟨len, h⟩) else false

/-- No policy sets distances, and BGP routes learned over sessions have positive distances, so
a router's BGP candidates are never its connected routes. -/
def adminOk (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false) &&
  r.externalPeers.all (fun e => 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
  r.bgpLinks.all fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)

/-- The origin's connected route to the destination wins its main RIB, and its redistribution
gives a BGP route to the destination; every route it may hold for the destination is its own,
which it advertises from its BGP RIB (or a connected route, which is no BGP candidate). -/
def originOk (U : Nat → Array Route) (r : Router) : Bool :=
  (r.base.any fun y => y.network == dst) &&
  (r.base.all fun y => y.network != dst ||
    (y.admin == 0 && y.metric == 0 && !y.nonRouting &&
      match r.bgp with
      | some p =>
        (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech y with
            | .ok (some z) => z.network == dst
            | _ => false
          | none => false
      | none => false)) &&
  r.config.exportBgpFromBgpRib &&
  (U r.index).all fun b => b.network != dst || b.bgp.map (·.receivedFrom) == some .self ||
    (!b.nonRouting && b.admin == 0)

/-- A router that is not the origin offers its main RIB no route to the destination but BGP's,
selects one best path, and every route it may hold for the destination is a routing route. -/
def destOk (U : Nat → Array Route) (r : Router) : Bool :=
  r.base.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  (U r.index).all fun b => b.network != dst || !b.nonRouting

/-- Over session `l` of router `v` from router `u`, every route `u` may select for the
destination (one that is not a connected route) gets through, with `u`'s address as next hop. -/
def linkOk (U : Nat → Array Route) (u v : Router) (l : BgpLink) : Bool :=
  u.bgp.isSome && !l.session.reverse.additionalPaths &&
  (U u.index).all fun b => b.network != dst || (!b.nonRouting && b.admin == 0) ||
    match Bgp.exportRoute u.config l.session.reverse b with
    | .ok (some e) => match Bgp.importRoute v.config l.session e with
      | .ok (some z) => z.nextHop == .ip l.session.remoteIp && z.protocol != .aggregate &&
          z.network == dst
      | _ => false
    | _ => false

/-- The checks on the network as a whole. -/
def netOk (U : Nat → Array Route) : Bool :=
  N.stepCheck && N.blockCheck block U menu &&
  (List.range N.size).all fun i => match N.routers[i]? with
    | some r => r.index == i && fwdRouterB r && connOk r && adminOk r &&
        r.bgpLinks.all fun l => l.sender != i
    | none => true

/-- The origin exists and passes `originOk`. -/
def originCheck (U : Nat → Array Route) : Bool :=
  match origin? N with
  | some o => originOk U N.routers[o]
  | none => false

/-! ## The CB-graph -/

/-- The CB-roots: `conn` everywhere; `orig`, and `reach` from it, at the origin. -/
def roots : List (Root N.size Fact) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
  match origin? N with
  | some o => [{ router := o, concl := .orig }, { router := o, own := [.orig], concl := .reach }]
  | none => []

/-- The links over which `reach` spreads. -/
def edgeOk (U : Nat → Array Route) (u v : Fin N.size) : Bool :=
  u != v && destOk U N.routers[v] &&
  N.routers[v].bgpLinks.any fun l => l.sender == u.val && linkOk U N.routers[u] N.routers[v] l

/-- The CB-edges: `reach` over each link that passes `edgeOk`, given the router's `conn`. -/
def edges (U : Nat → Array Route) : List (Edge N.size Fact) :=
  (List.finRange N.size).flatMap fun v =>
    (List.finRange N.size).filterMap fun u =>
      if edgeOk N U u v then
        some { src := u, prem := .reach, dst := v, own := [.conn], concl := .reach }
      else none

end FatTree.Reference
