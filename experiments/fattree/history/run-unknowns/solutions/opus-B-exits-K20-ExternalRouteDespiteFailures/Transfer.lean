import experiments.fattree.runs.trial.Parse

/-!
# Export and import of a route, through policies of the fragment
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Policy

theorem export_eq {c : Configuration} {s : Bgp.Session} {r pre : Route} {b : Body} {acc : Bool}
    {L : Option (Array Community)}
    (hw : wrapperBody c s.localEnd.af.exportPolicy = some b)
    (hfmt : useOutputAttributesFor c = false)
    {pv : String → Bool} (hpfx : ∀ name l, c.routeFilterLists.find? name = some l → l.permits r.network = pv name)
    (habs : absBody c r.communities.contains pv b = some (acc, L))
    (hpre : Bgp.preExport s r = some pre) :
    ∃ o', Keeps pre o' ∧ o'.communities = commsOut r.communities pre.bgp.isSome pre.communities L ∧
      Bgp.exportRoute c s r = .ok (if acc then some (Bgp.postExport s r.nextHopIp? o') else none) := by
  obtain ⟨n, cm, rm, cn, rn, hn, hc, hr, hd⟩ := wrapperBody_eq hw
  have hctx : CtxOk c (Bgp.policyContext c s .out r) := ⟨rfl, hfmt, rfl⟩
  obtain ⟨o', hp, k, hcm⟩ := process_wrapper c (Bgp.policyContext c s .out r) hctx pv hpfx n cm rm cn rn b
    pre acc L hc hr habs hd
  refine ⟨o', k, hcm, ?_⟩
  unfold Bgp.exportRoute
  simp only [hpre, hn]
  simp only [bind, Except.bind, hp, pure, Except.pure]
  cases acc <;> rfl

theorem import_eq {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} {nh : Ip}
    {name : String} {b : Body} {acc : Bool} {L : Option (Array Community)}
    (hpol : s.localEnd.af.importPolicy = some name) (hrm : rmBody c name = some b)
    (hfmt : useOutputAttributesFor c = false)
    {pv : String → Bool} (hpfx : ∀ name l, c.routeFilterLists.find? name = some l → l.permits r.network = pv name)
    (hbgp : r.bgp = some attrs) (hnh : r.nextHopIp? = some nh)
    (habs : absBody c r.communities.contains pv b = some (acc, L)) :
    let B : Route := { r with
      admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nh,
      protocol := if s.isEbgp then .bgp else .ibgp
      bgp := some { attrs with
        receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
        originMechanism := .learned
        receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }
    ∃ o', Keeps B o' ∧ o'.communities = commsOut r.communities true attrs.communities L ∧
      Bgp.importRoute c s r =
        .ok (if Bgp.AsPath.containsAs attrs.asPath s.localAs then none else if acc then some o' else none) := by
  intro B
  obtain ⟨⟨n, hn⟩, hd⟩ := rmBody_eq hrm
  have hctx : CtxOk c (Bgp.policyContext c s .in r) := ⟨rfl, hfmt, rfl⟩
  obtain ⟨o', hp, k, hcm⟩ := process_rm c (Bgp.policyContext c s .in r) hctx pv hpfx n b B acc L habs (by omega)
  refine ⟨o', k, ?_, ?_⟩
  · rw [hcm]; rfl
  · unfold Bgp.importRoute
    simp only [hbgp, hnh, hpol, Option.bind_some, hn]
    by_cases hl : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hl, pure, Except.pure]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      simp only [bind, Except.bind, pure, Except.pure]
      have hp' := hp
      simp only [B] at hp'
      rw [hp']

end FatTree.Exits.K20.Trial
