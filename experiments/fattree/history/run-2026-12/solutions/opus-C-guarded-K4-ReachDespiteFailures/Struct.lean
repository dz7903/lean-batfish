import experiments.fattree.runs.trial.Redist

/-!
# Facts about the structure of the network, by computation

The topology, the sessions and what the configurations define (no static, generated, OSPF or
IS-IS routes; the connected routes of the links), decided by evaluating the network.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model

/-- The checks on router `i`, other than those on its sessions. -/
def routerShapeB (i : Nat) (r : Router) : Bool :=
  r.index == i && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospf.isNone && r.isis.isNone && r.ospfLocal.isEmpty && r.isisLocal1.isEmpty &&
  r.isisLocal2.isEmpty && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.addPathSessions.isEmpty && r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.base.all (fun y => y.admin == 0 && y.metric == 0 && !y.nonRouting) &&
  (if i = 12 then
    r.base.all (fun y => !block y.network || (y.bgp.isNone && !y.generated &&
      y.protocol == .connected)) && r.base.any (fun y => block y.network)
   else r.base.all (fun y => !block y.network))

/-- The checks on the sessions of router `i`: from another router of the network, without
add-path or generated routes, and over a link whose connected route router `i` has. -/
def linkShapeB (i : Nat) (r : Router) : Bool :=
  r.bgpLinks.all fun l => decide (l.sender < 20) && l.sender != i &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    r.base.any (fun y => y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      !y.nonForwarding)

theorem size_eq : network.size = 20 := by native_decide

theorem routerShape : ∀ i : Fin network.size, routerShapeB i.val network.routers[i] = true := by
  native_decide

theorem linkShape : ∀ i : Fin network.size, linkShapeB i.val network.routers[i] = true := by
  native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem edge0_0_bgp : ∃ p, network.routers[12]!.bgp = some p ∧
    p.redistributionPolicy = some redistName ∧ p.independentNetworkPolicy = none := by
  native_decide

theorem edge0_0_host : 12 < snapshot.configs.size ∧
    LeanBatfish.Model.uniqueHost snapshot (snapshot.configs[12]!).hostname = true ∧
    (network.routers[12]!).config.hostname = (snapshot.configs[12]!).hostname := by
  native_decide

theorem edge0_0_policy :
    ((snapshot.configs[12]!).routingPolicies.find? redistName).isSome = true := by
  native_decide

end FatTree.Guarded.K4.Proof
