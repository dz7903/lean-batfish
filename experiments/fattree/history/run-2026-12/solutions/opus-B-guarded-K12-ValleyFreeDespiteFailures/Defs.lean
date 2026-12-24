import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed objects of the proof

The routes each router may hold for the destination (`U`, a fixpoint checked by
`Network.blockRouterCheck`), the CB-graph's roots and edges, the chains that certify fault
tolerance, and the checks the proof evaluates.
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The outputs of a step that produce a route. -/
def someOf : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- The generated-route attribute policy, as `sendFitsB` uses it. -/
def genAttr (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What each router gets in the block from what each router may hold (`U`): one round of
the closure that `Network.blockRouterCheck` asks for. -/
def blockStep (N : Network) (block : Prefix → Bool) (U : Array (Array Route)) :
    Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let inB := fun (x : Route) => block x.network
    let base := r.base.filter inB
    let redist : Array Route := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => (cur.filter inB).flatMap fun x => someOf (Bgp.redistribute r.config p pol mech x)
          | none => #[]
      | none => #[]
    let recv : Array Route := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k => ((U.getD l.sender #[]).filter inB).flatMap fun x =>
          let s := l.session.reverse
          let outs := someOf (Bgp.exportRoute k.config s x) ++
            (if x.isBgpRoute then #[] else someOf (Bgp.exportMainRibRoute k.config s x (genAttr k)))
          outs.flatMap fun y => (someOf (Bgp.importRoute r.config l.session y)).filter inB
      | none => #[]
    (base ++ redist ++ recv).foldl (fun acc x => if acc.contains x then acc else acc.push x) cur

def blockIter (N : Network) (block : Prefix → Bool) : Nat → Array (Array Route)
  | 0 => N.routers.map fun _ => #[]
  | n + 1 => blockStep N block (blockIter N block n)

/-- The block: the destination. -/
def blk (n : Prefix) : Bool := n == dst

/-- The routes each router may hold for the destination. -/
def UA : Array (Array Route) := blockIter network blk 7

def U (i : Nat) : Array Route := UA.getD i #[]

/-- No peer outside the network. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Valley-freedom -/

def upDownB (l : List Nat) : Bool := (List.range (l.length + 1)).any fun k =>
  decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match pathTiers network i r with
  | some l => upDownB l
  | none => false

/-! ## The CB-graph -/

/-- The converged predicates: the main RIB covers the router's own networks (`conn`), and the
router selects a route for the destination that it can send on (`route`). -/
inductive Idx
  | conn
  | route
  deriving DecidableEq, Repr, Hashable

/-- The routes the router keeps of its base routes in its main RIB. -/
def connOf (v : Nat) : Array Route := (network.routers.getD v default).base.filter (!·.nonRouting)

/-- `edge0_0`, which originates the destination. -/
def origin : Nat := 108

/-- A next hop the router reaches by one of its own networks. -/
def nhOk (v : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => (connOf v).any fun c => c.network == Prefix.make nh c.network.len
  | _ => false

/-- What router `u` sends to `v` over link `l` from route `b`, as `v` imports it, reaches the
destination through a next hop `v` resolves. -/
def passB (v : Nat) (l : BgpLink) (k : Router) (b : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse b with
  | .ok (some e) =>
    match Bgp.importRoute (network.routers.getD v default).config l.session e with
    | .ok (some z) => z.network == dst && nhOk v z
    | _ => false
  | _ => false

/-- The check of a CB-edge from `u` to `v`. -/
def edgeOk (u v : Nat) : Bool :=
  u != v && v != origin &&
  (network.routers.getD v default).base.all (fun c => !blk c.network) &&
  (U v).all (fun b => !blk b.network || !b.nonRouting) &&
  (network.routers.getD v default).bgpLinks.any fun l =>
    l.sender == u && !l.session.reverse.additionalPaths &&
    (network.routers.getD u default).bgp.isSome &&
    (U u).all fun b => !blk b.network || (u == origin && !b.nonRouting) ||
      passB v l (network.routers.getD u default) b

set_option maxRecDepth 100000 in
def allEdges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    ((network.routers.getD v.val default).bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then
        some { src := ⟨l.sender, h⟩, prem := .route, dst := v, own := [.conn], concl := .route }
      else none)

def edges : List (Edge network.size Idx) := allEdges.filter fun e => edgeOk e.src.val e.dst.val

theorem origin_lt : origin < network.size := by native_decide

def originFin : Fin network.size := ⟨origin, origin_lt⟩

def roots : List (Root network.size Idx) :=
  { router := originFin, own := [.conn], concl := .route } ::
    (List.finRange network.size).map fun v => { router := v, concl := .conn }

/-- The routers the requirement asks a route of. -/
def edgeRouters : List (Fin network.size) :=
  (List.finRange network.size).filter fun i => tier (hostOf network i) == some 0

def targets : List (Fin network.size × Idx) := edgeRouters.map fun i => (i, .route)

def certTable : List ((Fin network.size × Idx) × List Chain) :=
  targets.map fun t => (t, findChains roots edges 6 t.1 t.2)

def cert (t : Fin network.size × Idx) : List Chain :=
  ((certTable.find? fun p => p.1 == t).map (·.2)).getD []

/-! ## The origin -/

/-- Redistributing a route for the destination gives one. -/
def origOk (y : Route) : Bool :=
  match (network.routers.getD origin default).bgp with
  | some p => (bgpOrigination (network.routers.getD origin default).config p).any fun (name, mech) =>
      match name.bind (network.routers.getD origin default).config.routingPolicies.find? with
      | some pol =>
        match Bgp.redistribute (network.routers.getD origin default).config p pol mech y with
        | .ok (some z) => z.network == dst
        | _ => false
      | none => false
  | none => false

end FatTree.Guarded.K12.Proof

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model

/-- A route sent in the block, imported over `s` with configuration `c`, gives no route in the
block. -/
def noImp (c : Configuration) (s : Bgp.Session) : EvalM (Option Route) → Bool
  | .ok (some y) =>
    match Bgp.importRoute c s y with
    | .ok (some z) => !blk z.network
    | _ => true
  | _ => true

/-- The origin imports no route for the destination. -/
def noImportOrigin : Bool :=
  let r := network.routers.getD origin default
  r.bgpLinks.all fun l =>
    match network.routers[l.sender]? with
    | some k => !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (fun g => !blk g.network) &&
      (U l.sender).all fun x => !blk x.network ||
        (noImp r.config l.session (Bgp.exportRoute k.config l.session.reverse x) &&
          (x.isBgpRoute || noImp r.config l.session
            (Bgp.exportMainRibRoute k.config l.session.reverse x (genAttr k))))
    | none => true

/-- The origin makes no announcements and no aggregates, and what it may select for the
destination with `nonRouting` it originated itself. -/
def originOk : Bool :=
  let r := network.routers.getD origin default
  r.announcements.isEmpty && (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
  (U origin).all (fun y => !blk y.network || !y.nonRouting ||
    (y.bgp.map (·.receivedFrom) == some .self)) &&
  (U origin).all (fun y => !blk y.network || y.nonRouting || origOk y) &&
  noImportOrigin

end FatTree.Guarded.K12.Proof
