import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib
import experiments.fattree.runs.trial.Reject

/-!
# Computed facts about the network

The routes each router may hold for the destination (`U`), computed as a closure, and the
checks that the proofs rely on, each decided by `native_decide` in `Solution`.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

abbrev N : Network := FatTree.Open.K4.network

/-- The block: the destination only. -/
def blk (n : Prefix) : Bool := n == dst

def okSome : EvalM (Option Route) → Option Route
  | .ok (some y) => some y
  | _ => none

/-- The attribute policies of generated routes, as `sendFitsB` passes them. -/
def attrPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `r` gets over link `l` from route `x` of the sender. -/
def recvFrom (r : Router) (l : BgpLink) (x : Route) : Array Route :=
  match N.routers[l.sender]? with
  | none => #[]
  | some k =>
    let imp (e : EvalM (Option Route)) : Array Route := match okSome e with
      | some y => (okSome (Bgp.importRoute r.config l.session y)).toArray
      | none => #[]
    imp (Bgp.exportRoute k.config l.session.reverse x) ++
      (if x.isBgpRoute then #[] else
        imp (Bgp.exportMainRibRoute k.config l.session.reverse x (attrPol k)))

/-- What router `r` originates from route `x` of its main RIB. -/
def origFrom (r : Router) (x : Route) : Array Route :=
  match r.bgp with
  | none => #[]
  | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => (okSome (Bgp.redistribute r.config p pol mech x)).toArray
    | none => #[]

def addAll (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) acc

def growU (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let mine := U.getD i #[]
    let o := mine.flatMap (origFrom r)
    let rc := r.bgpLinks.flatMap fun l => (U.getD l.sender #[]).flatMap (recvFrom r l)
    addAll mine ((o ++ rc).filter (blk ·.network))

def iterU : Nat → Array (Array Route)
  | 0 => N.routers.map fun r => r.base.filter (blk ·.network)
  | k + 1 => growU (iterU k)

def UArr : Array (Array Route) := iterU 12

/-- The routes router `k` may hold for the destination. -/
def U (k : Nat) : Array Route := UArr.getD k #[]

/-! ## Checks -/

/-- The connected routes of router `v` that its main RIB always keeps: base routes of the
best key. -/
def conns (v : Nat) : Array Route :=
  match N.routers[v]? with
  | some r => r.base.filter fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting
  | none => #[]

/-- The router at index `i` knows its index. -/
def indexB : Bool := (List.finRange N.size).all fun i => N.routers[i].index == i.val

/-- The block checks, with the peers outside the network rejecting the destination. -/
def blockB : Bool := N.routers.all fun r =>
  N.blockRouterCheck blk U (fun _ _ => #[]) r &&
    r.externalPeers.all fun e => importRejects r.config e.2 dst

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => upThenDownB l
  | none => false

/-- Every route of `U` for the destination is valley-free. -/
def valleyB : Bool := (List.finRange N.size).all fun i => (U i.val).all fun r => !blk r.network || vfB i r

/-- No router has a session with itself. -/
def noSelfB : Bool := (List.finRange N.size).all fun i => N.routers[i].bgpLinks.all (·.sender != i.val)

/-- Every router runs BGP without multipath. -/
def bgpB : Bool := N.routers.all fun r => match r.bgp with
  | some p => !(Bgp.ribSettings p).multipath
  | none => false

/-- What makes a best path for the destination exported: it was originated by the router
itself, or it is a connected route the main RIB keeps (mode A); or the main RIB has no other
route in the block than BGP routes of one key (mode B). -/
def activeB (v : Nat) : Bool :=
  match N.routers[v]? with
  | none => false
  | some r =>
    r.base.all (outsideB blk ·.network) &&
      (U v).all fun b => !blk b.network || (!b.nonRouting &&
        (U v).all fun b' => !blk b'.network || Rib.mainPreference b' == Rib.mainPreference b)

/-- A next hop resolves on a connected route the main RIB keeps. -/
def resolvesB (v : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate ||
      (conns v).any fun c => !c.nonForwarding && c.network == Prefix.make nh c.network.len
  | _ => true

/-- Over link `l` of router `v`, every route of the sender for the destination is exported,
imported, and resolves. -/
def edgeOkB (v : Nat) (l : BgpLink) : Bool :=
  match N.routers[v]?, N.routers[l.sender]? with
  | some r, some k =>
    !l.session.reverse.additionalPaths &&
    (U l.sender).all fun x => !blk x.network || (conns l.sender).contains x ||
      match okSome (Bgp.exportRoute k.config l.session.reverse x) with
      | some e => match okSome (Bgp.importRoute r.config l.session e) with
        | some z => resolvesB v z
        | none => false
      | none => false
  | _, _ => false

/-- edge0_0 originates the destination from a connected route. -/
def e00 : Nat := 12

def originB : Bool :=
  match N.routers[e00]? with
  | some r => (conns e00).any fun c => c.network == dst && (origFrom r c).any (·.network == dst)
  | none => false


/-- edge0_0's routes for the destination that it originates itself. -/
def Own (x : Route) : Prop := x.bgp.map (·.receivedFrom) = some .self

instance : DecidablePred Own := fun _ => inferInstanceAs (Decidable (_ = _))

/-- Whether `comparePreference` agrees with `prefCmp` on `a` and `b` (`comparePreference_eq_prefCmp`). -/
def hlocB (st : Bgp.RibSettings) (a b : Route) : Bool :=
  !(st.localOriginationTieBreaker != .noPreference &&
      (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
      (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)

/-- At edge0_0: what it originates from its routes for the destination is its own, its own
routes beat the others for the destination, it exports from its BGP RIB, and its connected
routes are not its own. -/
def e00B : Bool :=
  match N.routers[e00]? with
  | some r => match r.bgp with
    | some p =>
      let st := Bgp.ribSettings p
      r.config.exportBgpFromBgpRib &&
      (conns e00).all (fun c => !decide (Own c)) &&
      ((U e00).all fun x => !blk x.network || (origFrom r x).all fun y => decide (Own y)) &&
      ((U e00).all fun c => !blk c.network || decide (Own c) || (U e00).all fun s =>
        !blk s.network || !decide (Own s) ||
          (decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0) && hlocB st c s && hlocB st s c))
    | none => false
  | none => false

/-! ## The CB-graph's roots and edges -/

inductive Idx | conn | dst
  deriving DecidableEq, Repr, Hashable

open LeanBatfish.Theory IndexedCBGraph

def edgeOf (v : Fin N.size) (l : BgpLink) : Option (Edge N.size Idx) :=
  if h : l.sender < N.size then
    if edgeOkB v l && activeB v then
      some { src := ⟨l.sender, h⟩, prem := .dst, dst := v, own := [.conn], concl := .dst }
    else none
  else none

def cbEdges : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v => N.routers[v].bgpLinks.toList.filterMap (edgeOf v)

theorem e00_lt : e00 < N.size := by native_decide

def e00F : Fin N.size := ⟨e00, e00_lt⟩

def cbRoots : List (Root N.size Idx) :=
  { router := e00F, own := [.conn], concl := .dst } ::
    (List.finRange N.size).map fun v => { router := v, concl := .conn }

def isEdgeB (i : Fin N.size) : Bool := tier (hostOf N i) == some 0

def targets : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter isEdgeB).map (·, .dst)

def cert (f : Fin N.size × Idx) : List Chain := findChains cbRoots cbEdges 2 f.1 f.2

def chainsB : Bool := targets.all fun f => chainsOk cbRoots cbEdges 1 f.1 f.2 (cert f)

end FatTree.Trial
