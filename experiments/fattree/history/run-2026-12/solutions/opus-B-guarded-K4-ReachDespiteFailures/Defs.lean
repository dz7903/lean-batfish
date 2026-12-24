import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of the 4-pod fat tree (`guarded`): definitions and computed checks

The destination's block (`blk`: the prefix 10.0.0.0/24), the routes each router may hold for it
(`U`, a closure computed from the configurations, validated by the library's
`Network.blockRouterCheck`), the converged predicates (`Q`), the CB-roots and CB-edges, and the
checks on the network that the verification conditions use (`allChecks`, by `native_decide`).
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree

/-- The block: the destination prefix. -/
def blk (p : Prefix) : Bool := p == dst

/-! ## The routes a router may hold for the destination -/

def addNew (acc : Array Route) (y : Route) : Array Route := if acc.contains y then acc else acc.push y

/-- One round of the closure: what each router may originate, or import from what its
neighbors may hold. -/
def stepU (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.mapIdx fun i r => Id.run do
    let mut acc := U.getD i #[]
    for x in r.base do
      if blk x.network then acc := addNew acc x
    if let some p := r.bgp then
      for (name, mech) in bgpOrigination r.config p do
        if let some pol := name.bind r.config.routingPolicies.find? then
          for x in U.getD i #[] do
            if blk x.network then
              if let .ok (some y) := Bgp.redistribute r.config p pol mech x then acc := addNew acc y
    for l in r.bgpLinks do
      let k := network.routers[l.sender]!
      for x in U.getD l.sender #[] do
        if blk x.network then
          if let .ok (some y) := Bgp.exportRoute k.config l.session.reverse x then
            if let .ok (some z) := Bgp.importRoute r.config l.session y then acc := addNew acc z
          if !x.isBgpRoute then
            if let .ok (some y) := Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) then
              if let .ok (some z) := Bgp.importRoute r.config l.session y then acc := addNew acc z
    return acc

def iterU : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => iterU n (stepU U)

def Utab : Array (Array Route) := iterU 7 (Array.replicate network.size #[])

/-- The routes router `k` may hold for the destination. -/
def U (k : Nat) : Array Route := Utab.getD k #[]

/-- Nothing comes from outside. -/
def menu (_ : Nat) (_ : Ip) : Array Route := #[]

/-! ## The CB-graph -/

inductive Idx
  | conn
  | dst
  deriving DecidableEq, Hashable, Repr

/-- `edge0_0`, which originates the destination. -/
def originIdx : Nat := 12

/-- The invariant. -/
def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlock blk (U v.val) X ∧ AllFwd X

/-- The converged predicates. `conn`: the next hops of the routes the router may learn resolve
in its main RIB, and its own routes for the destination are in it. `dst`: the router selects a
BGP route for the destination that it sends on. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, X => (∀ z ∈ U v.val, resolvedIn (Rib.ofRoutes X.main) z = true) ∧
      ∀ b ∈ network.routers[v].base, blk b.network = true → b ∈ X.main
  | .dst, X => ∃ r ∈ X.bgpBest, r.network = dst ∧ r.protocol = .bgp ∧
      (r.bgp.map (·.receivedFrom) = some .self ∨ ((∃ rs, X.main = mainRib rs) ∧ r ∈ X.main))

/-- The session `l` from `src` to `v` passes on every BGP route `src` may hold for the
destination, as a route `v` may hold. -/
def linkOk (k r : Router) (src v : Nat) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths && k.bgp.isSome &&
  (U src).all fun x => !(blk x.network && x.protocol == .bgp) ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some y) => match Bgp.importRoute r.config l.session y with
      | .ok (some z) => (U v).contains z && blk z.network
      | _ => false
    | _ => false

def edgesOf (v : Fin network.size) : List (Edge network.size Idx) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if linkOk network.routers[l.sender] network.routers[v] l.sender v.val l && l.sender != v.val then
        some { src := ⟨l.sender, h⟩, prem := .dst, dst := v, own := [.conn], concl := .dst }
      else none
    else none

def edges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v => if v.val = originIdx then [] else edgesOf v

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  ((List.finRange network.size).filter (·.val = originIdx)).map
    (fun v => { router := v, own := [.conn], concl := .dst })

/-- The targets: the destination at every edge router. -/
def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun i => tier (hostOf network i) == some 0).map (·, .dst)

def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 2 f.1 f.2

/-! ## Checks -/

/-- The next hops of the routes of `U i` are on connected subnets. -/
def connB (r : Router) (i : Nat) : Bool :=
  (U i).all fun z => match z.nextHop with
    | .ip nh => z.protocol == .aggregate ||
        r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len
    | _ => true

/-- A base route in the block is the only routing route of `U i` in the block. -/
def baseB (r : Router) (i : Nat) : Bool :=
  r.base.all fun b => !blk b.network ||
    (!b.nonRouting && (U i).all fun y => !blk y.network || y.nonRouting || y == b)

/-- Routers other than `edge0_0` have no base route in the block, and the routes they may hold
in it are routing BGP routes. -/
def transitB (r : Router) (i : Nat) : Bool :=
  r.base.all (outsideB blk ·.network) &&
  (U i).all fun x => !blk x.network || (!x.nonRouting && x.protocol == .bgp)

/-- `edge0_0` redistributes its base route for the destination; it learns no route in the
block; and the non-routing routes it may hold in it are BGP routes it originated. -/
def originB (r : Router) (i : Nat) : Bool :=
  (match r.bgp with
    | some p => p.aggregates.isEmpty &&
      match p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | some pol => r.base.any fun b => blk b.network && b ∈ U i &&
          match Bgp.redistribute r.config p pol .redistribute b with
          | .ok (some y) => blk y.network
          | _ => false
      | none => false
    | none => false) &&
  r.announcements.isEmpty &&
  r.bgpLinks.all (fun l => match network.routers[l.sender]? with
    | some k => !l.session.reverse.additionalPaths &&
        l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
        inU blk (U l.sender) (sendFitsB blk #[] k l.session.reverse r.config l.session)
    | none => false) &&
  (U i).all fun x => !blk x.network || !x.nonRouting ||
    (x.protocol == .bgp && x.bgp.map (·.receivedFrom) == some .self)

def routerB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.index == i.val &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.config.exportBgpFromBgpRib &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != i.val) &&
  network.blockRouterCheck blk U menu r && fwdRouterB r &&
  connB r i.val && baseB r i.val &&
  (if i.val = originIdx then originB r i.val else transitB r i.val)

def allChecks : Bool :=
  network.stepCheck && (List.finRange network.size).all routerB &&
  targets.all (fun f => chainsOk roots edges 1 f.1 f.2 (cert f)) &&
  decide (originIdx < network.size)

theorem allChecks_ok : allChecks = true := by native_decide

end FatTree.Guarded.K4.Proof
