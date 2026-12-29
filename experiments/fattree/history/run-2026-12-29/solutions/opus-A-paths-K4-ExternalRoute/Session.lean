import experiments.fattree.runs.trial.Shape

/-! # Export and import over a session, with route-map policies -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Policy

theorem export_eq {c : Configuration} {s : Bgp.Session} {x : Route} {rm : RM}
    {o : Option (List SetSt)} {cn xn wn cn' xn' : String}
    (hfmt : useOutputAttributesFor c = false)
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some ⟨wn, #[wrapStmt cn xn]⟩)
    (hc : c.routingPolicies.find? cn = some ⟨cn', #[.static .returnTrue]⟩)
    (hx : c.routingPolicies.find? xn = some ⟨xn', #[rm.stmt]⟩) (hrun : rm.Run c x o)
    (hd : rm.depth ≤ 100) {pre : Route} (hpre : Bgp.preExport s x = some pre) :
    Bgp.exportRoute c s x =
      .ok (if o.isSome then some (Bgp.postExport s x.nextHopIp? (outRoute x pre o)) else none) := by
  unfold Bgp.exportRoute
  simp only [hpre, hpol]
  rw [policyContext_eq c s .out x hfmt, process_wrap rm c x .out _ o hrun hd cn xn wn cn' xn' hc hx]
  cases o <;> rfl

/-- The route an import policy starts from. -/
def importBase (s : Bgp.Session) (r : Route) (attrs : BgpAttrs) (nhip : Ip) : Route :=
  { r with
    admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nhip
    protocol := if s.isEbgp then .bgp else .ibgp
    bgp := some { attrs with
      receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
      originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem import_eq {c : Configuration} {s : Bgp.Session} {y : Route} {rm : RM}
    {o : Option (List SetSt)} {n : String} {attrs : BgpAttrs} {nhip : Ip}
    (hfmt : useOutputAttributesFor c = false) (hb : y.bgp = some attrs)
    (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    (hnh : y.nextHopIp? = some nhip)
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some ⟨n, #[rm.stmt]⟩)
    (hrun : rm.Run c y o) (hd : rm.depth ≤ 100) :
    Bgp.importRoute c s y =
      .ok (if o.isSome then some (outRoute y (importBase s y attrs nhip) o) else none) := by
  unfold Bgp.importRoute
  simp only [hb, hloop, hnh, hpol, Bool.false_eq_true, ite_false]
  rw [policyContext_eq c s .in y hfmt, process_rm rm c y .in _ o hrun n _ hd]
  cases o <;> simp only [outState_output, bind, Except.bind, pure, Except.pure, Option.isSome_some,
    Option.isSome_none, ite_true, Bool.false_eq_true, ite_false] <;> rfl

theorem import_none {c : Configuration} {s : Bgp.Session} {y : Route}
    (hb : y.bgp = none) : Bgp.importRoute c s y = .ok none := by
  unfold Bgp.importRoute; simp [hb, pure, Except.pure]

end FatTree.Paths.K4.Trial
