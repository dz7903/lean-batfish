import experiments.fattree.runs.trial.Iface
import LeanBatfishLib.Smt.Staged.Classes

/-!
# Facts about the topology and the configurations, checked by computation

None of these mentions a route of the run: they are about the routers' configurations, their
sessions and their own (connected and local) routes, and the topology.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The block of the proof: the destination prefix. -/
def block (q : Prefix) : Bool := q == FatTree.dst

/-- The router `edge0_0`. -/
theorem size_eq : network.size = 180 := by native_decide

def originIdx : Fin network.size := ⟨108, size_eq ▸ (by decide : 108 < 180)⟩

/-- A base route of distance and metric 0 for the subnet of address `ip`, of length 31. -/
def connectedFor (r : Router) (ip : Ip) : Bool :=
  r.base.any fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
    c.network == Prefix.make ip ⟨31, by decide⟩

/-- The checks on one router. -/
def routerOk (r : Router) : Bool :=
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.announcements.isEmpty && r.externalPeers.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    l.sender != r.index && decide (l.sender < 180) && connectedFor r l.session.remoteIp) &&
  (if roleOf r.index = .origin then
    r.base.all (fun c => !block c.network || (c.bgp.isNone && !c.generated && c.protocol == .connected))
  else r.base.all (outsideB block ·.network))

/-- The checks on every router, and their indices. -/
def routersOkN (N : Network) : Bool :=
  (List.finRange N.size).all fun i =>
    N.routers[i].index == i.val && routerOk N.routers[i]

/-- `edge0_0`'s origination: its redistribution policy, the connected route of the destination. -/
def originOkN (N : Network) (o : Fin N.size) : Bool :=
  roleOf 108 == .origin &&
  N.routers[o].config.exportBgpFromBgpRib &&
  (match N.routers[o].bgp with
    | some p => p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy.isNone
    | none => false) &&
  ((LeanBatfish.Staged.configAt snapshot 108).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome &&
  N.routers[o].base.any (fun c => c.network == FatTree.dst && c.admin == 0 &&
    c.metric == 0 && !c.nonRouting && c.bgp.isNone && c.protocol == .connected) &&
  (List.finRange N.size).all fun i => (roleOf i.val == .origin) == (i.val == 108)

/-- Each router's configuration is the snapshot's of the same index. -/
def configsOkN (N : Network) (S : Snapshot) : Bool :=
  N.size == S.configs.size &&
  (List.finRange N.size).all fun i =>
    if h : i.val < S.configs.size then
      uniqueHost S S.configs[i.val].hostname &&
      N.routers[i].config.hostname == S.configs[i.val].hostname
    else false


def routersOk : Bool := routersOkN network
def originOk : Bool := originOkN network originIdx
def configsOk : Bool := configsOkN network snapshot

end FatTree.Guarded.K12.Trial
