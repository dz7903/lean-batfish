import experiments.fattree.runs.trial.Defs

/-!
# Structural facts about the network, checked by computation

Facts about the topology and the configurations (no route of BGP is mentioned): router
indices, sessions, the processes the routers run, the connected routes that resolve the
sessions' next hops, `edge0_0`'s redistribution policy, and the roles.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The origin's index. -/
abbrev o : Nat := 300

def out (n : Prefix) : Bool := outsideB block n

/-- A connected route that resolves next hop `ip`. -/
def resolves (ip : Ip) (y : Route) : Bool :=
  y.nonRouting == false && y.nonForwarding == false && y.admin == 0 && y.metric == 0 &&
    y.network == Prefix.make ip y.network.len

def linkOk (i : Nat) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && l.sender != i &&
    (network.routers[l.sender]!).bgp.isSome &&
    l.session.reverse.additionalPaths == false &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (out ·.network) &&
    (network.routers[i]!).base.any (resolves l.session.remoteIp)

def routerOk (i : Nat) : Bool :=
  let r := network.routers[i]!
  r.index == i && r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.ospf.isNone && r.isis.isNone &&
    r.externalPeers.isEmpty && r.announcements.isEmpty &&
    r.conditionalStatics.all (out ·.network) && r.vrf.generatedRoutes.all (out ·.network) &&
    r.ospfLocal.all (out ·.network) && r.isisLocal1.all (out ·.network) &&
    r.isisLocal2.all (out ·.network) &&
    r.base.all (fun y => out y.network || (i == o && y.bgp.isNone && !y.generated)) &&
    (match r.bgp with
      | some p => p.aggregates.all (out ·.network) && !(Bgp.ribSettings p).multipath
      | none => false) &&
    r.bgpLinks.all (linkOk i) &&
    decide (i < snapshot.configs.size) &&
    r.config.hostname == (snapshot.configs[i]!).hostname &&
    uniqueHost snapshot (snapshot.configs[i]!).hostname

def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

def originOk : Bool :=
  let r := network.routers[o]!
  role o == .origin && (List.range network.size).all (fun i => role i != .origin || i == o) &&
    r.config.exportBgpFromBgpRib &&
    (match r.bgp with
      | some p => p.redistributionPolicy == some redistName && p.independentNetworkPolicy == none
      | none => false) &&
    ((configAt snapshot o).routingPolicies.find? redistName).isSome &&
    r.base.any (fun y => y.bgp.isNone && !y.generated && y.protocol == .connected &&
      y.network == FatTree.dst && y.nonRouting == false && y.admin == 0 && y.metric == 0)

def edgeOk : Bool :=
  (List.range network.size).all fun i =>
    FatTree.tier (network.routers[i]!).config.hostname != some 0 || role i == .edge || role i == .origin

def allOk : Bool :=
  network.size == 500 && (List.range network.size).all routerOk && originOk && edgeOk &&
    network.stepCheck

theorem allOk_eq : allOk = true := by native_decide


/-- Every router exports from its BGP RIB (as Cisco IOS does). -/
def exportOk : Bool :=
  (List.range network.size).all fun i => (network.routers[i]!).config.exportBgpFromBgpRib

theorem exportOk_eq : exportOk = true := by native_decide

end FatTree.Irregular.K20.Sol
