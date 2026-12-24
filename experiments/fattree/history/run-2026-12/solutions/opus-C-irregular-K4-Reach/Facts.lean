import experiments.fattree.runs.trial.Redist
import experiments.fattree.runs.trial.Lemmas

/-!
# Facts about the network, checked by computation

Topology and configuration literals only: indices, hostnames, sessions, the processes the
routers run, the networks of their configured routes. Nothing here is about a route that moves
through a policy.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The connected route of an interface. -/
def connB (y : Route) : Bool := y.bgp.isNone && !y.generated && y.protocol == .connected

/-- What is checked of each router. -/
def routerB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.index == i.val &&
  decide (i.val < snapshot.configs.size) &&
  uniqueHost snapshot (snapshot.configs[i.val]!).hostname &&
  r.config.hostname == (snapshot.configs[i.val]!).hostname &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.externalPeers.isEmpty &&
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network)
    | none => false) &&
  fwdRouterB r &&
  r.base.all (fun y => outsideB block y.network || (i.val == 12 && connB y && !y.nonRouting)) &&
  (i.val == 12 → r.base.any fun y => y.network == FatTree.dst && !y.nonRouting) &&
  r.bgpLinks.all fun l =>
    decide (l.sender < network.size) && l.sender != i.val &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    r.base.any fun y => y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ && !y.nonRouting

theorem routers_ok : ∀ i : Fin network.size, routerB i = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem size_eq : network.size = 20 := by native_decide

theorem bgp12 : (network.routers[12]!).bgp = some p12 := by native_decide

theorem origination12 :
    bgpOrigination (Staged.configAt snapshot 12) p12 =
      [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)] := by
  native_decide

theorem redistPolicy12 :
    ((Staged.configAt snapshot 12).routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by
  native_decide

/-- Each pair of `cbLinks` is a BGP session of the network. -/
theorem cbLinks_ok :
    cbLinks.all (fun (u, w) => decide (u < network.size) && decide (w < network.size) &&
      u != w && (network.routers[w]!).bgpLinks.any (·.sender == u)) = true := by
  native_decide

end FatTree.Irregular.K4.Trial
