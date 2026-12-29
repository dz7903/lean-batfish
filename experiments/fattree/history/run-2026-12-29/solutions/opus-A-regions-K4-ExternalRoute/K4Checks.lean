import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.runs.trial.RouteFacts

/-! # The computed checks on the network with 4 regions -/

namespace Trial.K4

open LeanBatfish LeanBatfish.Model Company

abbrev N := Company.Regions.K4.network

theorem step : N.stepCheck = true := by native_decide
theorem conn : N.routers.all connCheckB = true := by native_decide
theorem fwd : N.routers.all fwdRouterB = true := by native_decide

theorem indexB : (List.finRange N.size).all (fun i => N.routers[i].index == i.val) = true := by
  native_decide
theorem bgpB : (List.finRange N.size).all (fun i => N.routers[i].bgp.isSome) = true := by
  native_decide
theorem sessionsB : (List.finRange N.size).all (fun i => N.routers[i].bgpLinks.all fun l =>
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive) = true := by
  native_decide

theorem checks : NetChecks N where
  step := step
  conn := conn
  fwd := fwd
  index i := by
    have := List.all_eq_true.mp indexB i (List.mem_finRange i)
    simpa using this
  bgp i := List.all_eq_true.mp bgpB i (List.mem_finRange i)
  sessions i l hl := by
    have := Array.all_eq_true'.mp (List.all_eq_true.mp sessionsB i (List.mem_finRange i)) l hl
    simpa using this

theorem safeB : (List.finRange N.size).all (fun i =>
    let r := N.routers[i]
    r.announcements.isEmpty && (match r.bgp with | some bp => bp.aggregates.isEmpty | none => true) &&
    r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone &&
    r.isis.isNone &&
    (r.bgpLinks.all fun l => l.session.reverse.localEnd.peer.generatedRoutes.isEmpty) &&
    (r.base.all fun b => ownBlocks.any fun q => q.containsPrefix b.network)) = true := by
  native_decide

theorem safeChecks : SafeChecks N := by
  have h := fun i => List.all_eq_true.mp safeB i (List.mem_finRange i)
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none, Array.all_eq_true',
    List.any_eq_true] at h
  refine ⟨fun i => (h i).1.1.1.1.1.1.1, fun i bp hbp => ?_, fun i => (h i).1.1.1.1.1.2,
    fun i => (h i).1.1.1.1.2, fun i => (h i).1.1.1.2, fun i => (h i).1.1.2,
    fun i l hl => (h i).1.2 l hl, fun i b hb => (h i).2 b hb⟩
  have := (h i).1.1.1.1.1.1.2
  rw [hbp] at this
  simpa using this

end Trial.K4
