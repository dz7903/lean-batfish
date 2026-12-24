import experiments.fattree.runs.trial.Defs

/-!
# The converges-before graph of the destination, and the checks on the network's structure

* Invariant of router `v`: it keeps the block of the destination in the interface of its role
  (`KeepsBlockP blk (PI v)`), and every route it holds is usable for forwarding (`AllFwd`).
* Converged predicates (`Q`):
  - `conn`: the addresses of the router's BGP neighbors resolve in its main RIB;
  - `orig` (`edge0_0`): its main RIB has a non-BGP route for the destination;
  - `has`: it has a best path for the destination with BGP attributes that it advertises
    (active in its main RIB, or originated by itself).
* CB-roots: `conn` at every router; `orig` at `edge0_0`; `has` at `edge0_0`, given `orig`.
* CB-edges: `has` along every link on which the destination travels (`delivers`), given the
  receiver's `conn`.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph

set_option maxRecDepth 1000000

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == dstP

/-- The interface of router `i`. -/
def PI (i : Nat) : Route → Prop := Iface (role i)

/-- No peer outside the network. -/
def MI : Nat → Ip → Route → Prop := fun _ _ _ => False

/-- Router `v`. -/
abbrev rt (v : Fin network.size) : Router := network.routers[v.val]'v.isLt

/-- The invariant. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (PI v.val) x ∧ AllFwd x

/-- The converged predicates. -/
inductive Idx | conn | orig | has
  deriving DecidableEq, Repr, Hashable, BEq

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, x => ∀ l ∈ (rt v).bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ y ∈ x.main, y.network = dstP ∧ y.bgp = none
  | .has, x => ∃ b ∈ x.bgpBest, b.network = dstP ∧ b.bgp.isSome = true ∧
      ((Rib.ofRoutes x.main).isActive b = true ∨ b.bgp.map (·.receivedFrom) = some .self)

/-- `edge0_0`. -/
def e00Idx : Nat := 108

def roots : List (Root network.size Idx) :=
  ((List.finRange network.size).map fun v => { router := v, concl := .conn }) ++
  ((List.finRange network.size).filter (·.val == e00Idx)).flatMap fun v =>
    [{ router := v, concl := .orig }, { router := v, own := [.orig], concl := .has }]

/-- The CB-edges of router `v`: one per link on which the destination travels to it. -/
def edgesAt (v : Fin network.size) : List (Edge network.size Idx) :=
  (rt v).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if delivers (role l.sender) (role v) then
        some { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.conn], concl := .has }
      else none
    else none

def edges : List (Edge network.size Idx) := (List.finRange network.size).flatMap edgesAt

/-- The edge routers, each with `has`. -/
def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun i => decide (FatTree.tier (FatTree.hostOf network i) = some 0)).map (·, .has)

/-- The chains, found by search (the check `chainsOk` is what is trusted). -/
def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 6 f.1 f.2

/-! ## The checks on the structure of the network -/

/-- The checks on router `v`. -/
def routerChk (v : Nat) : Bool :=
  let r := network.routers[v]!
  r.index == v &&
  r.config.hostname == (configAt snapshot v).hostname &&
  uniqueHost snapshot (configAt snapshot v).hostname &&
  decide (v < snapshot.configs.size) &&
  ((role v == .e00) == (v == e00Idx)) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) &&
  r.isisLocal1.all (outsideB blk ·.network) &&
  r.isisLocal2.all (outsideB blk ·.network) &&
  (if v == e00Idx then
    r.base.all (fun y => !blk y.network ||
      (y.bgp.isNone && y.protocol == .connected && !y.generated)) &&
    r.base.any (fun y => y.network == dstP && !y.nonRouting)
  else r.base.all (outsideB blk ·.network)) &&
  r.announcements.all (outsideB blk ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.externalPeers.isEmpty &&
  fwdRouterB r &&
  r.config.exportBgpFromBgpRib &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != v &&
    (match network.routers[l.sender]? with
      | some _ => !l.session.reverse.additionalPaths &&
          l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network)
      | none => false) &&
    r.base.any (fun y => y.network == Prefix.make l.session.remoteIp 31 && !y.nonRouting))

/-- The checks on `edge0_0`'s BGP process. -/
def e00Chk : Bool :=
  match network.routers[e00Idx]!.bgp with
  | some p => p.routerId == ⟨2886729770⟩ && p.ebgpAdminCost == 20 &&
      p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
      p.independentNetworkPolicy == none &&
      ((configAt snapshot e00Idx).routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~").isSome
  | none => false

/-- All the checks on the structure. -/
def structChk : Bool :=
  decide (network.size = 180) && (List.range network.size).all routerChk && e00Chk &&
    network.stepCheck

/-- The chain certificates. -/
def chainsChk : Bool := targets.all fun f => chainsOk roots edges 5 f.1 f.2 (cert f)

end FatTree.Guarded.K12.Trial
