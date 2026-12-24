import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# Computed data for the proof of `FatTree.Guarded.K12.valley_free`

`U v`: every route for the destination that router `v` may ever hold (main RIB, BGP RIB),
computed as a closure over the sessions. The checks in `Solution.lean` verify that it is
closed (`Network.blockRouterCheck`).
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model

def blk (p : Prefix) : Bool := p == FatTree.dst

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def optArr (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => #[y]
  | _ => #[]

/-- What router `r` may get in the block from the routes `U` of all routers. -/
def grow1 (net : Array Router) (U : Array (Array Route)) (r : Router) : Array Route :=
  let mine := U.getD r.index #[]
  let base := r.base.filter (blk ·.network)
  let orig : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => acc ++ (mine.filter (blk ·.network)).flatMap fun x =>
            optArr (Bgp.redistribute r.config p pol mech x)
        | none => acc
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l =>
    match net[l.sender]? with
    | some k =>
      let s := l.session.reverse
      ((U.getD l.sender #[]).filter (blk ·.network)).flatMap fun x =>
        let imp (e : EvalM (Option Route)) : Array Route := match e with
          | .ok (some y) => optArr (Bgp.importRoute r.config l.session y)
          | _ => #[]
        imp (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?))
    | none => #[]
  addNew mine (base ++ orig ++ recv)

def growAll (net : Array Router) (U : Array (Array Route)) : Array (Array Route) :=
  net.map (grow1 net U)

def closure (net : Array Router) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let V := growAll net U; if V == U then U else closure net n V

def table : Array (Array Route) :=
  closure network.routers 50 (network.routers.map fun _ => #[])

def U (k : Nat) : Array Route := table.getD k #[]

/-- A route that can be in a BGP RIB of a router whose sessions have distance 20 at least. -/
def bgpable (x : Route) : Bool := x.nonRouting || 20 ≤ x.admin

/-- The next hops router `r` resolves through its connected routes. -/
def hopIps (r : Router) : List Ip := r.bgpLinks.toList.map (·.session.remoteIp)

def nhOk (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => (hopIps r).contains nh
  | _ => true

/-- Every route for the destination that the sender may hold in its BGP RIB, sent over link
`l` to `r`, gets imported with a next hop in `hopIps r`. -/
def edgeOkB (net : Array Router) (r : Router) (l : BgpLink) : Bool :=
  match net[l.sender]? with
  | some k => k.bgp.isSome && !l.session.reverse.additionalPaths &&
    (U l.sender).all fun x => !blk x.network || !bgpable x ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => z.network == FatTree.dst && nhOk r z
        | _ => false
      | _ => false
  | none => false

/-- Router-wide checks for the liveness argument. -/
def routerOkB (r : Router) : Bool :=
  match r.bgp with
  | some p => r.config.keepsAdmin && r.announcements.isEmpty && p.aggregates.isEmpty &&
      !(Bgp.ribSettings p).multipath && r.externalPeers.isEmpty &&
      r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
      r.bgpLinks.all (fun l => 20 ≤ Bgp.adminCost l.session.localEnd.process
        (if l.session.isEbgp then .bgp else .ibgp))
  | none => false

/-- Each next hop in `hopIps` resolves through a connected route of the router. -/
def connOkB (r : Router) : Bool :=
  (hopIps r).all fun ip => r.base.any fun b =>
    b.network == Prefix.make ip b.network.len && b.admin == 0 && b.metric == 0 &&
      !b.nonRouting && !b.nonForwarding

/-- The origin: `edge0_0`. -/
def e0 : Nat := ((network.find? "edge0_0").map (·.val)).getD 0

/-- Its connected route for the destination. -/
def c0 : Route := ((network.routers.getD e0 default).base.find? (·.network == FatTree.dst)).getD default

/-- The origin: `c0` is a connected route it holds, which it redistributes into BGP; the BGP
routes it may hold for the destination are its own. -/
def originOkB (r : Router) : Bool :=
  r.base.contains c0 && c0.network == FatTree.dst && c0.admin == 0 && c0.metric == 0 &&
    !c0.nonRouting &&
  (match r.bgp with
    | some p => (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech c0 with
          | .ok (some y) => y.network == FatTree.dst
          | _ => false
        | none => false
    | none => false) &&
  r.config.exportBgpFromBgpRib &&
  (U r.index).all fun x => !blk x.network || !bgpable x ||
    (x.bgp.map (·.receivedFrom)) == some .self

/-- The other routers: no base route for the destination, and the routes they may hold for it
are routing routes. -/
def otherOkB (r : Router) : Bool :=
  r.base.all (outsideB blk ·.network) &&
  (U r.index).all fun x => !blk x.network || !x.nonRouting

/-! ## Valley-free paths, by computation -/

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upDownB l
  | none => false

/-! ## The CB-graph's roots and edges -/

/-- The converged predicates: `conn`, the router's main RIB resolves its BGP neighbors'
addresses; `orig`, its main RIB holds `c0`; `has`, it has a best BGP route for the destination
that it sends on. -/
inductive Pred
  | conn
  | orig
  | has
  deriving DecidableEq, Hashable, Repr

open LeanBatfish.Theory.IndexedCBGraph

/-- Roots: `conn` at every router; `orig`, and `has` from `orig`, at the origin `o`. -/
def rootsOf (N : Network) (o : Fin N.size) : List (Root N.size Pred) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := o, concl := .orig }, { router := o, own := [.orig], concl := .has }]

/-- Edges: `has` over every session that passes `edgeOkB`, into routers other than `o`. -/
def edgesOf (N : Network) (o : Nat) : List (Edge N.size Pred) :=
  (List.finRange N.size).flatMap fun v =>
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        if edgeOkB N.routers N.routers[v] l && v.val != o && l.sender != v.val then
          some { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.conn], concl := .has }
        else none
      else none

/-- The checks on router `v`, with the roots `R` and edges `E`. -/
def routerChecksB (N : Network) (o : Fin N.size) (R : List (Root N.size Pred))
    (E : List (Edge N.size Pred)) (v : Fin N.size) : Bool :=
  routerOkB N.routers[v] && connOkB N.routers[v] && N.routers[v].index == v.val &&
    (v == o || otherOkB N.routers[v]) &&
    (U v.val).all (fun r => !(r.network == FatTree.dst) || vfB N v r) &&
    chainsOk R E 0 v .has (findChains R E 1 v .has)

/-- All the checks. -/
def checksB (N : Network) (o : Fin N.size) : Bool :=
  let R := rootsOf N o
  let E := edgesOf N o.val
  N.stepCheck && N.routers.all (N.blockRouterCheck blk U (fun _ _ => #[])) &&
    (List.finRange N.size).all (routerChecksB N o R E) && originOkB N.routers[o]

theorem e0_lt : e0 < network.size := by native_decide

def e0F : Fin network.size := ⟨e0, e0_lt⟩

end FatTree.Guarded.K12.Sol
