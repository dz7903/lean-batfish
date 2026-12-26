import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.StepOk2

/-!
# The CB-graph of one destination

For a destination `D` (the server subnet of one edge router), `Dest.cbGraph` is a `SystemCBGraph`
of the network:

* the invariant of router `v` is `KeepsBlockP` for the block of `D.d`, with the interface of
  `v`'s role (`PR`);
* the converged predicates are `false`: the main RIB holds the router's connected routes
  (`ConnQ`), and `true`: the router selects a BGP route for `D.d` (`DstQ`);
* the roots: `ConnQ` at every router, and `DstQ` at the origin given its own `ConnQ`; the edges:
  `DstQ` over every link the table marks as delivering, given the receiver's own `ConnQ` (the
  next hop must resolve).

`main` concludes that every edge router eventually selects a BGP route for `D.d`, from the
verification conditions of the links (`hvc`, `hspec`, by the solver), of the origination
(`horig`, by the solver), and from checks by computation on the topology and configuration
literals (`netCheck`, `Dest.check`).
-/

namespace FatTree.Tenants.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt
open LeanBatfish.Reasoning Std.WP IndexedCBGraph

/-! ## Checks by computation (no route involved) -/

/-- Whether router `v` has a connected route for a prefix containing `ip`: what makes a BGP next
hop `ip` resolve once the main RIB holds the router's connected routes. -/
def coversB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun y => !y.nonRouting && y.admin == 0 && y.metric == 0 && !y.nonForwarding &&
    (List.range 33).any fun len =>
      if h : len < 33 then y.network == Prefix.make ip ⟨len, h⟩ else false

/-- What every router's configuration and adjacencies are like, independently of the
destination: routers are numbered in order, only BGP runs, nothing is
originated besides by redistribution, and BGP next hops are on connected subnets. -/
def routerB (v : Nat) : Bool :=
    let r := network.routers[v]!
    r.index == v && r.addPathSessions.isEmpty && r.announcements.isEmpty && r.conditionalStatics.isEmpty &&
    r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty && r.isisLocal1.isEmpty &&
    r.isisLocal2.isEmpty && r.ospf.isNone && r.isis.isNone && r.externalPeers.isEmpty &&
    r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
    (match r.bgp with
      | some p => p.aggregates.isEmpty && p.independentNetworkPolicy.isNone &&
          r.config.exportBgpFromBgpRib
      | none => false) &&
    r.bgpLinks.all fun l => decide (l.sender < network.size) && l.sender != v &&
      !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
      l.session.reverse.localEnd.peer.generatedRoutes.isEmpty && coversB r l.session.remoteIp

def netCheck : Bool := (List.range network.size).all routerB

theorem network_size : network.size = 20 := by native_decide

/-! ## The CB-graph -/

def blk (D : Dest) (q : Prefix) : Bool := q == D.d

/-- The interface of router `i`. -/
def PP (D : Dest) (i : Nat) : Route → Prop := PR D (D.role i)

/-- The main RIB holds the router's connected routes. -/
def ConnQ (v : Fin network.size) (X : RouterState) : Prop :=
  ∃ rs, X.main = mainRib rs ∧ ∀ y ∈ network.routers[v].base,
    y.nonRouting = false → y.admin = 0 → y.metric = 0 → y ∈ rs

/-- The router selects a BGP route for the destination. -/
def DstQ (D : Dest) (X : RouterState) : Prop :=
  ∃ r ∈ X.bgpBest, r.network = D.d ∧ r.protocol ≠ .connected

def Qc (D : Dest) (v : Fin network.size) : Bool → RouterState → Prop
  | false => ConnQ v
  | true => DstQ D

def Dest.originFin (D : Dest) : Fin network.size :=
  if h : D.origin < network.size then ⟨D.origin, h⟩ else ⟨0, by rw [network_size]; decide⟩

def Dest.roots (D : Dest) : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := false }) ++
    [{ router := D.originFin, own := [false], concl := true }]

def Dest.edges (D : Dest) : List (Edge network.size Bool) :=
  (List.finRange network.size).flatMap fun v =>
    (network.routers[v]).bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size ∧ D.deliver l.sender v.val = true then
        some { src := ⟨l.sender, h.1⟩, prem := true, dst := v, own := [false], concl := true }
      else none

/-! ## Checks by computation, continued -/

/-- The policies `callOk` does not check: they match a community list of two lines. -/
def badPolicy (v : Nat) (n : String) : Bool :=
  (v == 3 && n == "FROM-CORE3") || (v == 8 && n == "FROM-AGGR1_0")

/-- Every other policy passes `callOk`; every session's export policy is defined. -/
def polCheck : Bool :=
  (List.range network.size).all fun v =>
    let c := (network.routers[v]!).config
    (c.routingPolicies.all fun (n, p) =>
      badPolicy v n || Policy.callOk c (Policy.defaultNames c) policyFuel false p) &&
    (network.routers[v]!).bgpLinks.all fun l =>
      ((network.routers[l.sender]!).config.routingPolicies.find?
        l.session.reverse.localEnd.af.exportPolicy).isSome &&
      (network.routers[l.sender]!).config.exportBgpFromBgpRib

/-- The routers' configurations are the snapshot's, in order. -/
def bridgeCheck : Bool :=
  decide (snapshot.configs.size = network.size) &&
  (List.range network.size).all fun i =>
    uniqueHost snapshot snapshot.configs[i]!.hostname &&
      (network.routers[i]!).config.hostname == snapshot.configs[i]!.hostname

/-- What the CB-graph of `D` needs of the configuration literals and the topology: only the
origin has a route for `D.d` among its own routes, its connected route; it redistributes through
the policy of its `network` statements; and every edge router is connected to the roots. -/
def Dest.check (D : Dest) : Bool :=
  decide (D.origin < network.size) &&
  ((List.range network.size).all fun v =>
    (network.routers[v]!).base.all fun y =>
      y.network != D.d || (v == D.origin && y.bgp.isNone && !y.generated &&
        y.protocol == .connected)) &&
  ((network.routers[D.origin]!).base.any fun y =>
    y.network == D.d && !y.nonRouting && y.admin == 0 && y.metric == 0 && y.bgp.isNone &&
      !y.generated && y.protocol == .connected) &&
  ((network.routers[D.origin]!).bgp.map (·.redistributionPolicy) ==
    some (some "~BGP_REDISTRIBUTION_POLICY:default~")) &&
  ((network.routers[D.origin]!).config.routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~").isSome &&
  (List.finRange network.size).all fun v =>
    !(FatTree.tier (FatTree.hostOf network v) == some 0) || connected D.roots D.edges v true

/-! ## Facts proved by the solver -/

/-- The verification conditions of a destination, proved by the solver. -/
structure Facts (D : Dest) : Prop where
  /-- Every link of the table. -/
  vc : ∀ l ∈ D.table.links, D.table.Vc l
  /-- The two links left out of the table. -/
  spec : ∀ (v : Nat) (l : BgpLink), l ∈ (network.routers[v]!).bgpLinks →
    special.contains (l.sender, v) = true → ∀ x, x.network = D.d → PB D (D.role l.sender) x →
    Triple (transfer (network.routers[l.sender]!).config (network.routers[v]!).config l.session x)
      True (fun o => ∀ z, o = some z → PR D (D.role v) z) (fun _ => True)
  /-- The origin's redistribution of its connected route. -/
  orig : ∀ (p : BgpProcess) (pol : RoutingPolicy),
    (network.routers[D.origin]!).config.routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol →
    ∀ x, NonBgp x → x.network = D.d →
    Triple (Bgp.redistribute (network.routers[D.origin]!).config p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ PB D .origin z) (fun _ => False)

end FatTree.Tenants.K4.Sol
