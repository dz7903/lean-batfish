import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# Facts about the fat tree checked by computation
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The distances and origination facts that keep `edge0_0`'s connected route out of the BGP RIB. -/
def adminOkB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty &&
    (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
    r.externalPeers.isEmpty &&
    r.bgpLinks.all fun l => decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- `edge0_0` originates a route for the destination from its connected route. -/
def origOkB : Bool :=
  let r := network.routers[12]!
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech c0 with
        | .ok (some y) => y.network == dst
        | _ => false
      | none => false
  | none => false

theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem block1_ok : network.routers.all (network.blockRouterCheck blk1 U1 noMenu) = true := by
  native_decide
theorem block2_ok : network.routers.all (network.blockRouterCheck blk2 U2 noMenu) = true := by
  native_decide
theorem index_ok : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide
theorem admin_ok : network.routers.all adminOkB = true := by native_decide
theorem multipath_ok : ∀ i : Fin network.size, ∀ p, network.routers[i].bgp = some p →
    (Bgp.ribSettings p).multipath = false := by native_decide
theorem orig_ok : origOkB = true := by native_decide
theorem c0_base : (network.routers[12]!).base.contains c0 = true := by native_decide
theorem c0_nonRouting : c0.nonRouting = false := by native_decide
theorem c0_network : c0.network = dst := by native_decide
/-- At `edge0_0`, the only routing route for the destination is the connected one. -/
theorem e00_routing : (U1 12).all (fun y => y.network != dst || y.nonRouting || decide (y = c0)) = true := by
  native_decide
/-- At `edge0_0`, the good routes for the destination are originated and sent from the BGP RIB. -/
theorem e00_good : (U1 12).all (fun y => y.network != dst || !goodB y ||
    ((network.routers[12]!).config.exportBgpFromBgpRib &&
      (y.bgp.map (·.receivedFrom)) == some .self)) = true := by
  native_decide
/-- Elsewhere, the routes for the destination are routing routes, and the base routes are not
for the destination. -/
theorem others_routing : ∀ i : Fin network.size, i.val ≠ 12 →
    (U1 i.val).all (fun y => y.network != dst || !y.nonRouting) = true ∧
    network.routers[i].base.all (outsideB blk1 ·.network) = true := by native_decide
theorem no_self_links : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks, l.sender ≠ i.val := by
  native_decide
theorem edges_ne : ∀ e ∈ edgesOf, e.src ≠ e.dst := by native_decide
theorem certs_ok : ∀ f ∈ targets, chainsOk roots edgesOf 1 f.1 f.2 (cert f) = true := by native_decide
theorem edge_targets : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → (i, Idx.sel) ∈ targets := by
  native_decide
theorem vf_ok : ∀ i : Fin network.size, (U1 i.val).all (fun r => r.network != dst || vfB i r) = true := by
  native_decide

end FatTree.Guarded.K4.Trial
