import experiments.fattree.runs.trial.Graph

/-!
# Facts about the configurations and the topology, checked by computation

None of them mentions a BGP route: the processes the routers run, their sessions, their
interfaces' connected routes, the indices of the routers.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- A connected route of `edge0_0` to its servers, as `Connected` asks. -/
def connectedB (y : Route) : Bool :=
  y.protocol == .connected && y.bgp.isNone && !y.generated && !y.nonRouting && y.admin == 0

/-- The router has the connected route of the link to the neighbor at `ip`. -/
def linkRouteB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun y => !y.nonRouting && !y.nonForwarding && y.admin == 0 && y.metric == 0 &&
    decide (y.network = Prefix.make ip y.network.len)

/-- The checks on one router. -/
def routerB (N : Network) (r : Router) : Bool :=
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
    | none => false) &&
  r.ospf.isNone && r.isis.isNone && r.ospfExport.isNone && r.isisExport.isNone &&
  r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty &&
  r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.addPathSessions.isEmpty && r.config.keepsAdmin && r.config.exportBgpFromBgpRib &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && l.sender != r.index &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
    linkRouteB r l.session.remoteIp) &&
  r.base.all (fun y => !block y.network || (r.index == e00 && connectedB y)) &&
  (roleOf r.config.hostname == .e00) == (r.index == e00)

/-- The checks on every router of `N`. -/
def RoutersOk (N : Network) : Prop :=
  ∀ i : Fin N.size, N.routers[i].index = i.val ∧ routerB N N.routers[i] = true

theorem routers_ok : RoutersOk network := by
  unfold RoutersOk; native_decide

end FatTree.Guarded.K20.Trial
