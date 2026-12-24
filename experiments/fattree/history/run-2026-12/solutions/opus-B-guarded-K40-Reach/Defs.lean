import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Computable parts of the CB-graph for `Reach`, for any network

* `blk`: the block of the destination's network, and `Ufix`: the routes each router may hold
  for it (a fixpoint of what routers send, checked by `Network.blockRouterCheck`);
* `Idx`: the converged predicates' indices (`base`: connected routes in the main RIB, `dst`:
  a selected route for the destination);
* `parent`, `cbRoots`, `cbEdges`, `chainOf`: the CB-graph and a chain for each target;
* `edgeOkB`, `origOkB`: the checks behind the edges' and the origin's verification conditions.
-/

namespace FatTree.ReachCB

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The block: the destination's network. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def optRoutes (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => #[y]
  | _ => #[]

/-- What `k` sends over `s` of route `x`, imported over `s'` by configuration `c` (as in
`sendFitsB`). -/
def sendRoutes (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session) (x : Route) :
    Array Route :=
  let imp (e : EvalM (Option Route)) : Array Route := match e with
    | .ok (some y) => optRoutes (Bgp.importRoute c s' y)
    | _ => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

/-- One round: the routes a router may hold in the block, given what all may hold. -/
def growOne (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let mine := U.getD r.index #[]
  let inb := mine.filter (blk ·.network)
  let base := r.base.filter (blk ·.network)
  let orig : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => acc ++ inb.flatMap fun x => optRoutes (Bgp.redistribute r.config p pol mech x)
        | none => acc
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l =>
    match N.routers[l.sender]? with
    | some k => ((U.getD l.sender #[]).filter (blk ·.network)).flatMap
        (sendRoutes k l.session.reverse r.config l.session)
    | none => #[]
  dedup (mine ++ base ++ orig ++ recv)

def iterU (N : Network) : Nat → Array (Array Route)
  | 0 => N.routers.map fun _ => #[]
  | n + 1 => let U := iterU N n; N.routers.map (growOne N U)

/-- What router `r` gets from the routes `D` of each router, in the block: what it
redistributes of its own and what its neighbors send it. -/
def freshOf (N : Network) (skip : Nat → Bool) (D : Array (Array Route)) (r : Router) :
    Array Route :=
  let inb := (D.getD r.index #[]).filter (blk ·.network)
  let orig : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => acc ++ inb.flatMap fun x => optRoutes (Bgp.redistribute r.config p pol mech x)
        | none => acc
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l =>
    if skip l.sender then #[] else
    match N.routers[l.sender]? with
    | some k => ((D.getD l.sender #[]).filter (blk ·.network)).flatMap
        (sendRoutes k l.session.reverse r.config l.session)
    | none => #[]
  orig ++ recv

/-- Senders to skip when computing the table: edge routers other than the origin, which pass
on nothing they learn (the checks verify the table whatever it skips). -/
def skipEdges (N : Network) (orig : Nat) (k : Nat) : Bool :=
  k != orig && ((N.routers[k]?).map (·.config.hostname.startsWith "edge")).getD false

/-- Semi-naive rounds: the table and the routes added in the last round. -/
def stepD (N : Network) (skip : Nat → Bool) (p : Array (Array Route) × Array (Array Route)) :
    Array (Array Route) × Array (Array Route) :=
  let U := p.1
  let D := p.2
  -- `dedup` (compiled) keeps the routes of `U` first, then the new ones.
  let U' := N.routers.map fun r =>
    let fresh := freshOf N skip D r
    if fresh.isEmpty then U.getD r.index #[] else dedup (U.getD r.index #[] ++ fresh)
  let D' := N.routers.mapIdx fun i _ => (U'.getD i #[]).extract (U.getD i #[]).size
  (U', D')

def iterD (N : Network) (skip : Nat → Bool) (n : Nat) : Array (Array Route) × Array (Array Route) :=
  let U := N.routers.map fun r => dedup (r.base.filter (blk ·.network))
  Nat.repeat (stepD N skip) n (U, U)

/-- The routes each router may hold for the destination, from a table. -/
def Uof (T : Array (Array Route)) (i : Nat) : Array Route := T.getD i #[]

/-! ## Indices and checks -/

inductive Idx where
  | base
  | dst
  deriving DecidableEq, Repr

/-- The base routes that nothing beats in the main RIB. -/
def baseZero (r : Router) : Array Route :=
  r.base.filter fun c => !c.nonRouting && c.admin == 0 && c.metric == 0

/-- A learned route's next hop resolves in any main RIB built by `mainRib` that has the
router's `baseZero` routes. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || (baseZero r).any fun c => !c.nonForwarding &&
      (List.range 33).any fun len => if h : len < 33 then c.network == Prefix.make nh ⟨len, h⟩
        else false
  | _ => true

/-- The check of a link from `k` to `r`, over `l` (`l ∈ r.bgpLinks`): every route of `Uk` in
the block is sent and imported, with a next hop that resolves. -/
def linkOkB (k r : Router) (Uk : Array Route) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    inU blk Uk fun x => !x.bgp.isSome || match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => blk z.network && z.bgp.isSome && resolvesB r z
        | _ => false
      | _ => false

/-- The check of the CB-edge from `u` to `v`. -/
def edgeOkB (N : Network) (U : Nat → Array Route) (u v : Fin N.size) : Bool :=
  N.routers[u].bgp.isSome && N.routers[v].bgp.isSome &&
    N.routers[v].bgpLinks.any fun l => l.sender == u.val && linkOkB N.routers[u] N.routers[v] (U u) l

/-- `comparePreference` is `prefCmp` on `a` and `b` (`comparePreference_eq_prefCmp`). -/
def noLocalTieB (st : Bgp.RibSettings) (a b : Route) : Bool :=
  !(st.localOriginationTieBreaker != .noPreference &&
    (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
    (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)

/-- Among the routes `Uv` in the block, those with BGP attributes beat the others. -/
def domOkB (r : Router) (Uv : Array Route) : Bool :=
  match r.bgp with
  | some p => inU blk Uv fun c => c.bgp.isSome || inU blk Uv fun s => !s.bgp.isSome ||
      (noLocalTieB (Bgp.ribSettings p) c s && noLocalTieB (Bgp.ribSettings p) s c &&
        decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0))
  | none => true

/-- What the router redistributes of the routes `Uv` in the block has BGP attributes. -/
def redistBgpB (r : Router) (Uv : Array Route) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).all fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => inU blk Uv fun x =>
          match Bgp.redistribute r.config p pol mech x with
          | .ok (some y) => y.bgp.isSome
          | _ => true
      | none => true
  | none => true

/-- The origin redistributes one of its `baseZero` routes into a route for the destination. -/
def origOkB (r : Router) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => (baseZero r).any fun x =>
          match Bgp.redistribute r.config p pol mech x with
          | .ok (some y) => blk y.network && y.bgp.isSome
          | _ => false
      | none => false
  | none => false

/-! ## The CB-graph -/

def hostIs (N : Network) (v : Fin N.size) (pre : String) : Bool :=
  N.routers[v].config.hostname.startsWith pre

/-- The neighbors of `v`, by its BGP links. -/
def nbrs (N : Network) (v : Fin N.size) : List (Fin N.size) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then some ⟨l.sender, h⟩ else none

/-- Where `v` learns the destination from, in the fat tree: `edge0_0` originates it, aggregation
routers of pod 0 learn it from `edge0_0`, cores from aggregation routers of pod 0, other
aggregation routers from cores, edge routers from aggregation routers. -/
def parent (N : Network) (orig : Fin N.size) (v : Fin N.size) : Option (Fin N.size) :=
  if v = orig then none
  else if hostIs N v "aggr0_" then (nbrs N v).find? (· = orig)
  else if hostIs N v "core" then (nbrs N v).find? (hostIs N · "aggr0_")
  else if hostIs N v "aggr" then (nbrs N v).find? (hostIs N · "core")
  else if hostIs N v "edge" then (nbrs N v).find? (hostIs N · "aggr")
  else none

def cbRoots (N : Network) (orig : Fin N.size) : List (Root N.size Idx) :=
  { router := orig, own := [.base], concl := .dst } ::
    (List.finRange N.size).map fun v => { router := v, own := [], concl := .base }

def cbEdges (N : Network) (orig : Fin N.size) : List (Edge N.size Idx) :=
  (List.finRange N.size).filterMap fun v => (parent N orig v).map fun u =>
    { src := u, prem := .dst, dst := v, own := [.base], concl := .dst }

/-- The position of `v`'s edge in `cbEdges`. -/
def edgePos (N : Network) (orig : Fin N.size) : Array (Option Nat) :=
  ((List.finRange N.size).foldl (init := (#[], 0)) fun (acc, k) v =>
    match parent N orig v with
    | some _ => (acc.push (some k), k + 1)
    | none => (acc.push none, k)).1

/-- The edges from the origin to `v`, by position. -/
def pathTo (N : Network) (orig : Fin N.size) (pos : Array (Option Nat)) :
    Nat → Fin N.size → List Nat
  | 0, _ => []
  | fuel + 1, v => match parent N orig v, pos.getD v.val none with
    | some u, some k => pathTo N orig pos fuel u ++ [k]
    | _, _ => []

def chainOf (N : Network) (orig : Fin N.size) (pos : Array (Option Nat)) (f : Fin N.size × Idx) :
    List Chain :=
  [{ root := 0, edges := pathTo N orig pos 8 f.1 }]

def targets (N : Network) : List (Fin N.size × Idx) := (List.finRange N.size).map (·, .dst)

/-! ## All the checks -/

def routerOkAll (N : Network) (T : Array (Array Route)) (i : Fin N.size) : Bool :=
  N.routerOkB N.routers[i] && N.routers[i].index == i.val &&
    N.blockRouterCheck blk (Uof T) (fun _ _ => #[]) N.routers[i] && domOkB N.routers[i] (Uof T i) &&
    redistBgpB N.routers[i] (Uof T i)

/-- The checks of the routers `lo`, ..., `hi - 1`. -/
def chunkB (N : Network) (T : Array (Array Route)) (lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all fun i => if h : i < N.size then routerOkAll N T ⟨i, h⟩ else true

/-- The checks of the CB-graph. -/
def graphChecks (N : Network) (orig : Fin N.size) (T : Array (Array Route)) : Bool :=
  let U := Uof T
  let R := cbRoots N orig
  let E := cbEdges N orig
  let pos := edgePos N orig
  origOkB N.routers[orig] &&
  E.all (fun e => decide (e.src ≠ e.dst) && edgeOkB N U e.src e.dst) &&
  (targets N).all fun f => chainsOk R E 0 f.1 f.2 (chainOf N orig pos f)

end FatTree.ReachCB
