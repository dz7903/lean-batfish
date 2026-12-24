import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Checks by computation, for any network

`U` gives the routes for the destination each router can hold, and `e0` is the router that
originates the destination.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def menu (_ : Nat) (_ : Ip) : Array Route := #[]

/-- A connected route of the router covers `nh` (distance 0, metric 0). -/
def connB (rb : Router) (nh : Ip) : Bool :=
  (List.finRange 33).any fun len =>
    rb.base.any fun r => r.network == Prefix.make nh len && r.admin == 0 && r.metric == 0 &&
      !r.nonRouting && !r.nonForwarding

/-- The next hop of `z` resolves through a connected route of the router. -/
def resolvB (rb : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || connB rb nh
  | _ => true

/-- Route `x` sent by `ra` over link `l` of `rb` reaches `rb` as a route for the destination
whose next hop resolves. -/
def sendOkB (ra rb : Router) (l : BgpLink) (x : Route) : Bool :=
  match Bgp.exportRoute ra.config l.session.reverse x with
  | .ok (some y) => match Bgp.importRoute rb.config l.session y with
    | .ok (some z) => blk z.network && resolvB rb z
    | _ => false
  | _ => false

section
variable (N : Network) (U : Nat → Array Route) (e0 : Nat)

/-- The routes `a` may send for the destination: for `e0` its non-routing ones. -/
def sendable (a : Nat) (x : Route) : Bool :=
  blk x.network && (a != e0 || x.nonRouting)

/-- Over a session of `b` from `a`, every route for the destination `a` can hold and send
reaches `b`; `e0` keeps its routes for export as it exports from its BGP RIB. -/
def linkOk (ra rb : Router) (a : Nat) (l : BgpLink) : Bool :=
  l.sender == a && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (Model.outsideB blk ·.network) &&
    (U a).all fun x => !sendable e0 a x ||
      (sendOkB ra rb l x && (a != e0 ||
        (ra.config.exportBgpFromBgpRib && x.bgp.map (·.receivedFrom) == some .self)))

def linkB (a b : Nat) : Bool :=
  match N.routers[b]?, N.routers[a]? with
  | some rb, some ra => ra.bgp.isSome && rb.bgpLinks.any (linkOk U e0 ra rb a)
  | _, _ => false

/-- Router `b` (not `e0`) takes its routes for the destination from BGP only. -/
def targetB (b : Nat) : Bool :=
  b != e0 &&
  match N.routers[b]? with
  | some rb => (match rb.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
      rb.base.all (Model.outsideB blk ·.network) && (U b).all fun x => !blk x.network || !x.nonRouting
  | none => false

/-- `e0` originates the destination from a connected route, and learns nothing for it. -/
def originB : Bool :=
  match N.routers[e0]? with
  | some r => match r.bgp with
    | some p => r.announcements.isEmpty && p.aggregates.isEmpty &&
      r.base.any (fun c => blk c.network && c.admin == 0 && c.metric == 0 && !c.nonRouting &&
        (Model.bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech c with
            | .ok (some _) => true
            | _ => false
          | none => false) &&
      r.bgpLinks.all fun l => match N.routers[l.sender]? with
        | some k => !l.session.reverse.additionalPaths &&
            l.session.reverse.localEnd.peer.generatedRoutes.all (Model.outsideB blk ·.network) &&
            Model.inU blk (U l.sender) (Model.sendFitsB blk #[] k l.session.reverse r.config l.session)
        | none => false
    | none => false
  | none => false

/-- Every link of a path (each router reads the previous one) works for the destination. -/
def chainB : List Nat → Bool
  | a :: b :: rest => linkB N U e0 a b && targetB N U e0 b && chainB (b :: rest)
  | _ => true

/-- The routers' indices, and no router has a session with itself. -/
def indexB : Bool :=
  (List.range N.size).all fun i => match N.routers[i]? with
    | some r => r.index == i && r.bgpLinks.all (·.sender != i)
    | none => false

def blockB : Bool := N.routers.all (N.blockRouterCheck blk U menu)

end

/-- The links of a path. -/
def edgesOf : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: edgesOf (b :: rest)
  | _ => []

def lastD : List Nat → Nat
  | [a] => a
  | _ :: rest => lastD rest
  | [] => 0

def disjB (A B : List (Nat × Nat)) : Bool :=
  A.all fun x => B.all fun y => x != y && x != y.swap

def pairwiseB : List (List (Nat × Nat)) → Bool
  | [] => true
  | A :: rest => rest.all (disjB A) && pairwiseB rest

end FatTree.Sol
