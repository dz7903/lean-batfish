import experiments.fattree.runs.trial.Defs

/-!
# Facts about the topology and the configurations, by computation

Each fact is a Boolean check on the network's routers, their sessions and configuration
literals (their processes, policies, sessions and connected subnets); none is about the routes
the BGP links carry.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The block of the proof: the destination alone. -/
def block (n : Prefix) : Bool := decide (n = FatTree.dst)

/-- The BGP process: no multipath, no aggregates in the block, the BGP RIB exported. -/
theorem f_bgp : network.routers.all (fun r => match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.all (outsideB block ·.network)
    | none => false) = true := by native_decide

theorem f_export : network.routers.all (·.config.exportBgpFromBgpRib) = true := by native_decide

/-- Nothing but BGP and connected routes in the block, no OSPF, no IS-IS. -/
theorem f_others : network.routers.all (fun r =>
    r.conditionalStatics.all (outsideB block ·.network) &&
    r.vrf.generatedRoutes.all (outsideB block ·.network) &&
    r.ospfLocal.all (outsideB block ·.network) &&
    r.isisLocal1.all (outsideB block ·.network) &&
    r.isisLocal2.all (outsideB block ·.network) &&
    r.announcements.all (outsideB block ·.network)) = true := by native_decide

theorem f_ospf : network.routers.all (·.ospf.isNone) = true := by native_decide

theorem f_isis : network.routers.all (·.isis.isNone) = true := by native_decide

/-- The sessions with the WAN accept nothing for the destination. -/
theorem f_ext : network.routers.all (fun r =>
    r.externalPeers.all (fun (_, s) => rejectsNet FatTree.dst r.config s)) = true := by
  native_decide

/-- The sessions with the other routers. -/
theorem f_links : network.routers.all (fun r => r.bgpLinks.all (fun l =>
    match network.routers[l.sender]? with
    | some _ => !l.session.reverse.additionalPaths &&
        l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)
    | none => false)) = true := by native_decide

theorem f_self : network.routers.all (fun r => r.bgpLinks.all (·.sender != r.index)) = true := by
  native_decide

/-- `edge0_0`'s neighbors are aggregation routers of pod 0. -/
theorem f_e00nbr : network.routers.all (fun r => r.bgpLinks.all (fun l =>
    roleOf l.sender != .e00 || roleOf r.index == .a0)) = true := by native_decide

/-- A connected route to each neighbor's address. -/
theorem f_conn : network.routers.all (fun r => r.bgpLinks.all (fun l => r.base.any fun b =>
    !b.nonRouting && !b.nonForwarding && b.admin == 0 && b.metric == 0 &&
    b.network == Prefix.make l.session.remoteIp b.network.len)) = true := by native_decide

/-- The connected routes: only `edge0_0` has one in the block. -/
theorem f_base : network.routers.all (fun r => r.base.all (fun y => !block y.network ||
    (roleOf r.index == .e00 && y.metric == 0 && !y.generated && y.bgp.isNone))) = true := by
  native_decide

theorem index_ok : (List.range network.size).all
    (fun i => (network.routers[i]?.map (·.index)) == some i) = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem size_eq : network.size = 180 := by native_decide

/-- `edge0_0` is router 108. -/
theorem role_e00 : (List.range network.size).all
    (fun i => (roleOf i == .e00) == (i == 108)) = true := by native_decide

/-- `edge0_0`'s origination: its redistribution policy only, and a connected route for the
destination. -/
def e00Ok (r : Router) : Bool :=
  (match r.bgp with
    | some p => bgpOrigination r.config p ==
        [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)]
    | none => false) &&
  r.base.any fun b => block b.network && b.protocol == .connected && b.bgp.isNone &&
    !b.generated && !b.nonRouting && b.admin == 0 && b.metric == 0

theorem e00_ok : (network.routers[108]?).map e00Ok = some true := by native_decide

end FatTree.Open.K12.Trial
