import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Computed facts about the fat tree with 4 pods, policy `guarded`

The block of networks is the destination alone. `U v` over-approximates the routes for the
destination that router `v` can ever hold: a fixpoint of what routers originate, export and
import. The CB-graph's roots and edges are listed here, with the checks, computed on the model,
that the proof in `Solution.lean` relies on.
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The block: the destination alone. -/
def blk (p : Prefix) : Bool := p == dst

def addAll (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun a x => if a.contains x then a else a.push x) acc

def okSome : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- One round of the over-approximation: what each router originates, redistributes and
imports of what its neighbors may hold. -/
def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let mine := U.getD i #[]
    let fromBase := r.base.filter (blk ·.network)
    let redist := match r.bgp with
      | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => mine.foldl (init := acc) fun acc x =>
              if blk x.network then acc ++ okSome (Bgp.redistribute r.config p pol mech x) else acc
          | none => acc
      | none => #[]
    let recv := r.bgpLinks.foldl (init := #[]) fun acc l =>
      match N.routers[l.sender]? with
      | some k => (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
          if !blk x.network then acc else
          let s := l.session.reverse
          let e1 := okSome (Bgp.exportRoute k.config s x)
          let e2 := if x.isBgpRoute then #[] else okSome (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?)
          (e1 ++ e2).foldl (init := acc) fun acc y => acc ++ okSome (Bgp.importRoute r.config l.session y)
      | none => acc
    addAll mine (fromBase ++ redist ++ recv)

def iterU (N : Network) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => stepU N (iterU N n)

/-- The routes for the destination each router may hold (8 rounds reach the fixpoint; the
checks below do not depend on it being one). -/
def UU : Array (Array Route) := iterU network 8

def U (i : Nat) : Array Route := UU.getD i #[]

/-- Route `u` was originated by the router that holds it. -/
def selfB (u : Route) : Bool := (u.bgp.map (·.receivedFrom)) == some .self

/-- The keep condition of `Router.exportPairs`, for a route originated by the router or active in
its main RIB. -/
def keepOk (x : RouterState) (r : Route) : Bool :=
  selfB r || (Rib.ofRoutes x.main).isActive r

/-- A routing route with a distance below eBGP's: the connected route of `edge0_0`. -/
def lowAdmin (r : Route) : Bool := r.nonRouting == false && r.admin < 20

/-- Route `r` of the sender of link `l`, exported and imported by `rv` (router `v`), gives a
route for the destination in `U v`. -/
def passB (k rv : Router) (l : BgpLink) (v : Nat) (r : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse r with
  | .ok (some e) => match Bgp.importRoute rv.config l.session e with
    | .ok (some z) => blk z.network && (U v).contains z
    | _ => false
  | _ => false

/-- What router `v` imports over link `l` of what its neighbor may hold for the destination
lands in `U v`; and `v` takes the destination from BGP only. -/
def edgeOkB (v : Nat) (l : BgpLink) : Bool :=
  match network.routers[l.sender]?, network.routers[v]? with
  | some k, some rv =>
    k.config.exportBgpFromBgpRib && k.bgp.isSome && !l.session.reverse.additionalPaths &&
    rv.base.all (outsideB blk ·.network) && (U v).all (fun u => !blk u.network || !u.nonRouting) &&
    (U l.sender).all fun r => !blk r.network || lowAdmin r || passB k rv l v r
  | _, _ => false

/-- The next hops of the routes of `U v` resolve through `v`'s connected routes. -/
def resolveRouteB (rv : Router) (u : Route) : Bool :=
  match u.nextHop with
  | .ip nh => u.protocol == .aggregate ||
    rv.base.any (fun c => !c.nonRouting && c.network == Prefix.make nh c.network.len)
  | _ => true

def resolveOkB (v : Nat) : Bool :=
  match network.routers[v]? with
  | some rv => (U v).all fun u => !blk u.network || resolveRouteB rv u
  | none => false

/-- Per-router conditions of `bgpCandidates_admin` (with distance 20) and of the update. -/
def routerOkB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- The origin `edge0_0` (router 12). -/
def originIdx : Nat := 12

/-- `edge0_0` has a connected route for the destination; every routing route of `U` for the
destination is redistributed into BGP; every other one is originated by itself. -/
def okSomeB : EvalM (Option Route) → Bool
  | .ok (some _) => true
  | _ => false

/-- Route `u` is redistributed into BGP by one of the origination policies of `r`. -/
def redistB (r : Router) (p : BgpProcess) (u : Route) : Bool :=
  (bgpOrigination r.config p).any fun np =>
    match np.1.bind r.config.routingPolicies.find? with
    | some pol => okSomeB (Bgp.redistribute r.config p pol np.2 u)
    | none => false

def originRouteB (r : Router) (p : BgpProcess) (u : Route) : Bool :=
  !blk u.network || ((u.nonRouting || redistB r p u) && (lowAdmin u || selfB u))

def originOkB : Bool :=
  match network.routers[originIdx]? with
  | some r =>
    r.base.any (fun c => blk c.network && !c.nonRouting) &&
    match r.bgp with
    | some p => (U originIdx).all (originRouteB r p)
    | none => false
  | none => false

/-! ## The CB-graph's roots and edges -/

theorem size_eq : network.size = 20 := by native_decide

def origin : Fin network.size := ⟨originIdx, by rw [size_eq]; decide⟩

def edgesFor (v : Fin network.size) : List (Edge network.size Nat) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if edgeOkB v.val l then
        some { src := ⟨l.sender, h⟩, prem := 1, dst := v, own := [0], concl := 1 }
      else none
    else none

def cbEdges : List (Edge network.size Nat) := (List.finRange network.size).flatMap edgesFor

def cbRoots : List (Root network.size Nat) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := 0 }) ++
    [{ router := origin, own := [], concl := 2 }, { router := origin, own := [2], concl := 1 }]

def targets : List (Fin network.size × Nat) := (List.finRange network.size).map (·, 1)

def cert (f : Fin network.size × Nat) : List Chain := findChains cbRoots cbEdges 1 f.1 f.2

/-! ## The checks -/

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem block_ok : network.routers.all
    (network.blockRouterCheck blk U (fun _ _ => #[])) = true := by native_decide

theorem fwd_ok : network.routers.all fwdRouterB = true := by native_decide

theorem router_ok : network.routers.all routerOkB = true := by native_decide

theorem index_ok : (List.finRange network.size).all
    (fun i => network.routers[i].index == i.val) = true := by native_decide

theorem resolve_ok : (List.range network.size).all resolveOkB = true := by native_decide

theorem origin_ok : originOkB = true := by native_decide

theorem chains_ok : targets.all (fun f => chainsOk cbRoots cbEdges 0 f.1 f.2 (cert f)) = true := by
  native_decide

end FatTree.Guarded.K4.Trial

namespace FatTree.Guarded.K4.Trial
open LeanBatfish.Theory.IndexedCBGraph

theorem edges_ne_ok : cbEdges.all (fun e => e.src != e.dst) = true := by native_decide

end FatTree.Guarded.K4.Trial
