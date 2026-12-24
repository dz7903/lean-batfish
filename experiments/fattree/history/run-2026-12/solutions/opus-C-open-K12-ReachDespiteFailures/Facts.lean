import experiments.fattree.runs.trial.Iface

/-!
# Facts about the topology and the configurations, by computation

Checks that mention no route a link carries: the routers' indices and links, what is configured
outside the block, the base routes (connected and local routes from the interfaces), the
sessions' flags, and that the WAN's import rejects the destination (`rejectsNet`, a check of
the configuration alone).
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

attribute [local irreducible] FatTree.Open.K12.network

abbrev n : Nat := network.size

def outside (p : Prefix) : Bool := outsideB block p

/-- The checks of router `v`. -/
def routerOk (v : Nat) (r : Router) : Bool :=
  r.index == v && r.bgp.isSome && r.ospf.isNone && r.isis.isNone &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.conditionalStatics.all (outside ·.network) && r.vrf.generatedRoutes.all (outside ·.network) &&
  r.ospfLocal.all (outside ·.network) && r.isisLocal1.all (outside ·.network) &&
  r.isisLocal2.all (outside ·.network) && r.announcements.all (outside ·.network) &&
  r.bgp.all (fun p => p.aggregates.all (outside ·.network)) &&
  r.bgpLinks.all (fun l => decide (l.sender < n) && l.sender != v &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outside ·.network) &&
    r.base.any fun y => !y.nonRouting && y.network == Prefix.make l.session.remoteIp y.network.len) &&
  r.base.all (fun y => outside y.network ||
    (roleAt v == .e00 && y.bgp.isNone && y.protocol == .connected && !y.generated)) &&
  r.externalPeers.all (fun e => Staged.rejectsNet dst r.config e.2) &&
  fwdRouterB r &&
  (roleAt v != .e00 || v == 108)

def allRoutersOk : Bool := (List.range network.size).all fun v => routerOk v network.routers[v]!

theorem allRoutersOk_eq : allRoutersOk = true := by native_decide

theorem all_range_get {rs : Array Router} {f : Nat → Router → Bool}
    (h : (List.range rs.size).all (fun v => f v rs[v]!) = true) (v : Nat) (hv : v < rs.size) :
    f v rs[v] = true := by
  rw [List.all_eq_true] at h
  have h2 := h v (List.mem_range.mpr hv)
  rwa [getElem!_pos rs v hv] at h2

theorem routerOk_of (v : Fin n) : routerOk v (network.routers[v.1]'v.2) = true :=
  all_range_get (f := routerOk) allRoutersOk_eq v.1 v.2

theorem stepCheck_eq : network.stepCheck = true := by native_decide

/-! ## `edge0_0` -/

theorem size_gt : 108 < network.size := by native_decide

def e00 : Fin n := ⟨108, size_gt⟩

/-- `edge0_0`: its BGP process, its configuration as the snapshot's, and its connected route
for the destination. -/
def e00Ok : Bool :=
  let r := network.routers[108]!
  roleAt 108 == .e00 &&
  r.config.exportBgpFromBgpRib &&
  r.bgp.all (fun p => p.routerId == ⟨2886729770⟩ && p.ebgpAdminCost == 20 &&
    p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
    p.independentNetworkPolicy.isNone) &&
  r.config.hostname == (snapshot.configs[108]!).hostname &&
  uniqueHost snapshot (snapshot.configs[108]!).hostname &&
  r.base.any (fun y => y.network == dst && !y.nonRouting && y.admin == 0 && y.metric == 0)

theorem e00Ok_eq : e00Ok = true := by native_decide

theorem configs_size : 108 < snapshot.configs.size := by native_decide

end FatTree.Open.K12.Trial
