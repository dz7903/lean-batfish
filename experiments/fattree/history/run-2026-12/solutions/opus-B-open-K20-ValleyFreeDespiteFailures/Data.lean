import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Reject
import experiments.fattree.runs.trial.Lemmas

/-!
# Computed data for the proof

* `Utable`: the routes each router may hold for the destination, found by an untrusted
  fixpoint (semi-naive: each round only processes the routes found in the round before);
* the CB-graph: its roots and edges (`roots`, `edgesOf`);
* `allChecks`: every fact the proof takes from computation, about a table of routes. The proof
  evaluates `allChecks Utable` once (`native_decide`), so that the table is computed once.
-/

namespace FatTree.Open.K20.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The block of networks: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def optRoute : EvalM (Option Route) → Option Route
  | .ok (some y) => some y
  | _ => none

/-- The routes in the block that router `r` gets from the routes `fresh i` of each router. -/
def derived (r : Router) (fresh : Nat → Array Route) : Array Route := Id.run do
  let mut acc : Array Route := #[]
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in fresh r.index do
          if let some y := optRoute (Bgp.redistribute r.config p pol mech x) then
            acc := acc.push y
  for l in r.bgpLinks do
    let some k := network.routers[l.sender]? | continue
    let s := l.session.reverse
    for x in fresh l.sender do
      if let some e := optRoute (Bgp.exportRoute k.config s x) then
        if let some y := optRoute (Bgp.importRoute r.config l.session e) then
          acc := acc.push y
      if !x.isBgpRoute then
        if let some e := optRoute (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?) then
          if let some y := optRoute (Bgp.importRoute r.config l.session e) then
            acc := acc.push y
  return acc.filter (blk ·.network)

/-- Add the routes of `ys` that `known` lacks to `new`. -/
def addFresh (known : Array Route) (new ys : Array Route) : Array Route :=
  ys.foldl (fun acc y => if known.contains y || acc.contains y then acc else acc.push y) new

/-- Rounds of the fixpoint: `Us` the routes known, `D` those found in the last round. -/
def fixRounds : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, Us, _ => Us
  | n + 1, Us, D =>
    if D.all (·.isEmpty) then Us else
    let D' := network.routers.map fun r =>
      addFresh (Us.getD r.index #[]) #[] (derived r fun i => D.getD i #[])
    fixRounds n (Us.zipWith (· ++ ·) D') D'

def Utable : Array (Array Route) :=
  let D0 := network.routers.map fun r => addFresh #[] #[] (r.base.filter (blk ·.network))
  fixRounds 30 D0 D0

/-- The routes router `i` may hold for the destination, by table `Ut`. -/
def UT (Ut : Array (Array Route)) (i : Nat) : Array Route := Ut.getD i #[]

/-! ## Valley-free routes -/

def valleyFreeB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => upThenDownB l
  | none => false

/-! ## The CB-graph -/

inductive Idx
  | conn
  | sel
  deriving DecidableEq, Hashable, Repr

/-- Edge router `edge0_0`, which originates the destination. -/
def e00Nat : Nat := 300

def routerAt (i : Nat) : Router := network.routers.getD i default

/-- The router's main RIB has its connected routes for the addresses of its BGP neighbors, and
at `edge0_0` its connected route for the destination. -/
def connOkB (v : Nat) : Bool :=
  (routerAt v).bgpLinks.all (fun l => (routerAt v).base.any fun b =>
    !b.nonRouting && b.network == Prefix.make l.session.remoteIp b.network.len) &&
  (v != e00Nat || (routerAt v).base.any fun b => !b.nonRouting && b.network == FatTree.dst)

/-- A route a BGP RIB may select: not a routing route with distance 0. -/
def goodB (x : Route) : Bool := x.nonRouting || 1 ≤ x.admin

def isOtherEdge (u : Nat) : Bool :=
  (routerAt u).config.hostname.startsWith "edge" && u != e00Nat

/-- Every route of `U u` for the destination, sent from `u` over session `l` to `v`, arrives
at `v` with the neighbor's address as next hop. -/
def sendsAllB (Ut : Array (Array Route)) (u v : Nat) : Bool :=
  !isOtherEdge u && (routerAt v).bgp.isSome && (routerAt u).bgp.isSome &&
  match (routerAt v).bgpLinks.find? (·.sender == u) with
  | none => false
  | some l =>
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    (UT Ut u).all fun x => !blk x.network || !goodB x ||
      match Bgp.exportRoute (routerAt u).config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute (routerAt v).config l.session e with
        | .ok (some z) => z.network == FatTree.dst && z.nextHop == .ip l.session.remoteIp
        | _ => false
      | _ => false

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  (List.finRange network.size).filterMap fun v =>
    if v.val = e00Nat then some { router := v, own := [.conn], concl := .sel } else none

def edgesOf (Ut : Array (Array Route)) : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    (List.finRange network.size).filterMap fun u =>
      if (routerAt v.val).bgpLinks.any (·.sender == u.val) && sendsAllB Ut u.val v.val then
        some { src := u, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none

def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun i => FatTree.tier (FatTree.hostOf network i) == some 0).map
    (·, .sel)

/-! ## The checks -/

def indexOkB : Bool :=
  (List.range network.size).all fun i => (routerAt i).index == i &&
    (routerAt i).bgpLinks.all fun l => l.sender < network.size && l.sender != i

/-- What `bgpCandidates_admin` needs, with distance 1. -/
def admOkB : Bool :=
  network.routers.all fun r => r.config.keepsAdmin && r.announcements.isEmpty &&
    (match r.bgp with | some p => p.aggregates.isEmpty | none => true) &&
    r.externalPeers.all (fun e => 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
    r.bgpLinks.all (fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

def extOkB : Bool :=
  network.routers.all fun r => r.externalPeers.all fun (_, s) =>
    match s.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some pol => rejectFirst r.config pol FatTree.dst
    | none => false

/-- `edge0_0` turns each route for the destination of its main RIB into a BGP route. -/
def origOkB (Ut : Array (Array Route)) : Bool :=
  match (routerAt e00Nat).bgp with
  | none => false
  | some p => (UT Ut e00Nat).all fun y => !blk y.network || y.nonRouting ||
    (bgpOrigination (routerAt e00Nat).config p).any fun (name, mech) =>
      match name.bind (routerAt e00Nat).config.routingPolicies.find? with
      | some pol => (optRoute (Bgp.redistribute (routerAt e00Nat).config p pol mech y)).isSome
      | none => false

def chainsAllB (Ut : Array (Array Route)) : Bool :=
  let E := edgesOf Ut
  let S := Search.make roots E
  targets.all fun f => chainsOk roots E 9 f.1 f.2 (S.findChains 10 f.1 f.2)

def allChecks (Ut : Array (Array Route)) : Bool :=
  network.stepCheck && network.routers.all fwdRouterB && indexOkB && extOkB && admOkB &&
  (List.range network.size).all connOkB &&
  network.routers.all (network.blockRouterCheck blk (UT Ut) fun _ _ => #[]) &&
  (List.finRange network.size).all (fun i => (UT Ut i).all fun r =>
    !(r.network == FatTree.dst) || valleyFreeB i r) &&
  origOkB Ut && chainsAllB Ut

end FatTree.Open.K20.VF
