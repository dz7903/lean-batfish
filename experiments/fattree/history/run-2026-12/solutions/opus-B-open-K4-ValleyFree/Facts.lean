import experiments.fattree.runs.trial.Data

/-!
# Checks on the network, by evaluation
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model

theorem stepCheck_ok : N.stepCheck = true := by native_decide

theorem blockCheck_ok : N.routers.all (N.blockRouterCheck blk U menu0) = true := by native_decide

theorem index_ok : (List.finRange N.size).all (fun i => N.routers[i].index == i.val) = true := by
  native_decide

theorem fwd_ok : N.routers.all fwdRouterB = true := by native_decide

theorem wan_ok : N.routers.all (fun r => r.externalPeers.all fun e =>
    Wan.importRejects r.config e.2 FatTree.dst) = true := by native_decide

theorem vf_ok : (List.finRange N.size).all (fun i =>
    (U i.val).all fun r => !blk r.network || valleyFreeB i r) = true := by native_decide

/-- Every session's remote address is on a connected subnet of the router. -/
theorem conn_ok : N.routers.all (fun r => r.bgpLinks.all fun l => r.base.any fun c =>
    !c.nonRouting && c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩) = true := by
  native_decide

theorem multipath_ok : N.routers.all (fun r => match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) = true := by native_decide

/-- Routers other than the origin hold routing routes for the destination, and have none in
their configuration. -/
theorem others_ok : (List.finRange N.size).all (fun i => i.val == origin ||
    ((U i.val).all (fun r => !blk r.network || !r.nonRouting) &&
     N.routers[i].base.all (outsideB blk ·.network))) = true := by native_decide

/-- No router has conditional statics, generated routes, OSPF or IS-IS. -/
theorem plain_ok : N.routers.all (fun r => r.conditionalStatics.isEmpty &&
    r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone) = true := by native_decide

theorem c0_network : c0.network = FatTree.dst := by native_decide

theorem origin_lt : origin < N.size := by native_decide

theorem origin_ok :
    let r := N.routers.getD origin default
    c0 ∈ r.base ∧ c0.nonRouting = false ∧ c0.protocol = .connected ∧
    r.config.exportBgpFromBgpRib = true ∧ r.externalPeers.isEmpty ∧
    (r.base.all fun c => !blk c.network || c == c0) ∧
    ((U origin).all fun c => !blk c.network || c.nonRouting || c == c0) ∧
    (match r.bgp with
      | some p => (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech c0 with
            | .ok (some _) => true
            | _ => false
          | none => false
      | none => false) = true := by
  native_decide

/-- No router has announcements or aggregates. -/
theorem noAnn_ok : N.routers.all (fun r => r.announcements.isEmpty && match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false) = true := by native_decide

end FatTree.Open.K4.Sol
