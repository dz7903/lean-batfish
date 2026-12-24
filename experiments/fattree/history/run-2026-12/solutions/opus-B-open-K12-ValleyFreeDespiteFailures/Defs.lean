import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the CB-graph of VF (12 pods, policy `open`)

* `U k`: the routes for the destination that router `k` may hold (a fixed point of what routers
  originate and pass on, computed from empty sets);
* `NH k`: the next hops of the routes `k` learns for the destination;
* the CB-graph's roots and edges, and the chains for the fault-tolerance certificate;
* Boolean checks, evaluated by `native_decide` in `Checks.lean`.
-/

namespace FatTree.Open.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The block: the destination prefix only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-! ## The routes for the destination -/

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if blk y.network && !a.contains y then a.push y else a) acc

def optArr : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def genAttr (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U[i]!
    let acc := addNew cur (r.base.filter (blk ·.network))
    let orig := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => cur.flatMap fun x => optArr (Bgp.redistribute r.config p pol mech x)
          | none => #[]
      | none => #[]
    let acc := addNew acc orig
    let recv := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k => (U[l.sender]!).flatMap fun x =>
          let s := l.session.reverse
          let e1 := optArr (Bgp.exportRoute k.config s x)
          let e2 := if x.isBgpRoute then #[] else
            optArr (Bgp.exportMainRibRoute k.config s x (genAttr k))
          (e1 ++ e2).flatMap fun y => optArr (Bgp.importRoute r.config l.session y)
      | none => #[]
    addNew acc recv

def computeU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let U' := stepU N U; if U' == U then U else computeU N n U'

def UArr : Array (Array Route) := computeU network 20 (network.routers.map fun _ => #[])

def U (k : Nat) : Array Route := UArr[k]?.getD #[]

def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- The next hops of the routes for the destination that router `k` may hold. -/
def NH (k : Nat) : Array Ip :=
  (U k).filterMap fun x => match x.nextHop with
    | .ip nh => some nh
    | _ => none

/-- The base routes of router `k` for the destination. -/
def K (k : Nat) : Array Route := ((network.routers[k]?.map (·.base)).getD #[]).filter (blk ·.network)

/-! ## The CB-graph -/

inductive Idx
  | conn
  | sel
  deriving DecidableEq, Repr, Inhabited

def e00 : Nat := ((network.find? "edge0_0").map (·.val)).getD 0

def isBgpProto (r : Route) : Bool := r.protocol == .bgp || r.protocol == .ibgp

/-- The next hop of `z` is one of `NH k`. -/
def nhOk (k : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => (NH k).contains nh
  | _ => true

/-- What `k` sends over `l` (a link of `v`) of every route of `U k` gets to `v`. -/
def linkOk (v : Nat) (r : Router) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths &&
  match network.routers[l.sender]? with
  | some k => (U l.sender).all fun x => !(blk x.network && isBgpProto x) ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some y) => match Bgp.importRoute r.config l.session y with
        | .ok (some z) => blk z.network && nhOk v z
        | _ => false
      | _ => false
  | none => false

def edgeOkB (u v : Nat) : Bool :=
  u != v && match network.routers[v]? with
    | some r => r.bgpLinks.any fun l => l.sender == u && linkOk v r l
    | none => false

def rt (N : Network) (v : Fin N.size) : Router := N.routers[v]

def hasRoute (u : Nat) : Bool := (U u).any fun x => blk x.network && isBgpProto x

def edgesL : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    (((rt network v).bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then some (⟨l.sender, h⟩ : Fin network.size) else none)).filterMap
      fun u => if hasRoute u.val && edgeOkB u.val v.val then
        some { src := u, prem := .sel, dst := v, own := [.conn], concl := .sel } else none

def rootsL : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    ((List.finRange network.size).filter (·.val == e00)).map
      (fun v => { router := v, own := [.conn], concl := .sel })

def isEdgeB (i : Fin network.size) : Bool := FatTree.tier (FatTree.hostOf network i) == some 0

def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter isEdgeB).map (·, .sel)

instance : Hashable Idx := ⟨fun i => match i with | .conn => 0 | .sel => 1⟩

def certArr : Array (List Chain) :=
  let S := Search.make rootsL edgesL
  (List.finRange network.size).toArray.map fun v => S.findChains 6 v .sel

def cert (f : Fin network.size × Idx) : List Chain := certArr[f.1.val]?.getD []

/-! ## Valley-free paths -/

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def valleyB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => upDownB l
  | none => false

end FatTree.Open.K12.VF
