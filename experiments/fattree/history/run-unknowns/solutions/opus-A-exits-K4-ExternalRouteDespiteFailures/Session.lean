import experiments.fattree.runs.trial.Sound3

/-!
# Routes over a session, through the abstraction

`exportRoute` and `importRoute` on a route whose tracked communities are known, for a policy
whose abstract run is known.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Policy LeanBatfish.Bgp

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- A BGP route whose tracked communities are `K`. -/
structure RtOk (K : Bits) (r : Route) : Prop where
  bgp : r.bgp.isSome = true
  bits : ∀ c ∈ tracked, r.communities.contains c = K c
  nr : r.nonRouting = false
  proto : r.protocol = .bgp
  gen : r.generated = false

theorem contains_filter (cs : CommunitySet) (p : Community → Bool) (c : Community) :
    (cs.filter p).contains c = (cs.contains c && p c) := by
  simp only [CommunitySet.filter, CommunitySet.contains]
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem, Array.mem_filter, Bool.and_eq_true]

theorem tracked_standard : ∀ c ∈ tracked, c.isStandard = true ∧ c.isTransitive = true := by
  decide

theorem preExport_spec {s : Bgp.Session} {x : Route} {attrs : BgpAttrs} (hattrs : x.bgp = some attrs)
    (hebgp : s.isEbgp = true) (hna : attrs.communities.contains noAdvertise = false)
    (hne : attrs.communities.contains noExport = false)
    (hpath : allowAsPathOut attrs.asPath s.remoteAs s.localEnd.af.capabilities.allowRemoteAsOut = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut ≠ .exceptReceivedFrom) :
    ∃ pre, preExport s x = some pre ∧ pre.communities = x.communities ∧ pre.asPath = x.asPath ∧
      pre.nextHop = .discard ∧ pre.network = x.network ∧ pre.bgp.isSome = true ∧
      pre.nonRouting = false ∧ pre.protocol = .bgp ∧ pre.generated = x.generated := by
  have hrc : preExport.reflectedClusterList s x attrs (attrs.receivedFrom == ReceivedFrom.self) =
      some #[] := by
    simp [preExport.reflectedClusterList, hebgp, pure]
  have hm : (s.localEnd.af.capabilities.allowRemoteAsOut == AllowRemoteAsOut.exceptReceivedFrom) = false := by
    simpa using hmode
  simp only [preExport, hattrs, hna, hne, hebgp, hpath, hm, hrc, Bool.not_false, Bool.false_and,
    Bool.true_and, Bool.not_true, Bool.false_or, Bool.true_or, Bool.and_true, ite_true]
  simp [guard, hna, hne, hpath, hrc, Route.communities, Route.asPath, hattrs, bind, Option.bind, pure, failure]

/-- **Export.** -/
theorem export_spec {c : Configuration} {s : Bgp.Session} {x : Route} {K : Bits} {P : RoutingPolicy}
    (hx : RtOk K x) (hnet : External x.network) (hcisco : useOutputAttributesFor c = false)
    (hP : c.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    (hebgp : s.isEbgp = true) (hsend : s.localEnd.af.capabilities.sendCommunity = true)
    (hnoadv : K Bgp.noAdvertise = false) (hnoexp : K Bgp.noExport = false)
    (hpath : allowAsPathOut x.asPath s.remoteAs s.localEnd.af.capabilities.allowRemoteAsOut = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut ≠ .exceptReceivedFrom)
    {acc : Bool} {a : Bits} (habs : aProcess ⟨c, K⟩ P = some (acc, a)) {y : Option Route}
    (he : exportRoute c s x = .ok y) :
    (acc = false → y = none) ∧
    (acc = true → ∃ z, y = some z ∧ RtOk a z ∧ z.asPath = #[AsSet.single s.localAs] ++ x.asPath ∧
      z.nextHop = .ip s.localIp ∧ z.network = x.network) := by
  obtain ⟨hb, hbits, hnr, hproto, hgen⟩ := hx
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
  have hcomm : x.communities = attrs.communities := by simp [Route.communities, hattrs]
  have hasp : x.asPath = attrs.asPath := by simp [Route.asPath, hattrs]
  have hna : attrs.communities.contains noAdvertise = false := by
    rw [← hcomm, hbits _ (by decide)]; exact hnoadv
  have hne : attrs.communities.contains noExport = false := by
    rw [← hcomm, hbits _ (by decide)]; exact hnoexp
  obtain ⟨pre, hpre, hpc, hpa, hpn, hpnet, hpb, hpnr, hpproto, hpgen⟩ :=
    preExport_spec hattrs hebgp hna hne (hasp ▸ hpath) hmode
  unfold exportRoute at he
  rw [hpre] at he
  simp only [hP] at he
  cases hproc : process (policyContext c s .out x) P pre with
  | error e => simp [hproc, bind, Except.bind] at he
  | ok o =>
    simp only [hproc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
    have hctx : CtxOk ⟨c, K⟩ (policyContext c s .out x) := ⟨rfl, hcisco, rfl, hbits, hnet⟩
    obtain ⟨hacc, hbits', hnh', hasp', hb', hgen'⟩ :=
      process_abs hctx (fun c hc => by rw [hpc]; exact hbits c hc) hpb (by rw [hpgen]; exact hgen) habs hproc
    have hnr' := process_nonRouting hproc
    have hpr' := process_protocol hproc
    have hnet' := process_network hproc
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · subst hf; rw [hacc] at he; simp at he; exact he.symm
    · subst ht; rw [hacc] at he; simp at he
      refine ⟨_, he.symm, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [postExport]
      · intro c' hc'
        obtain ⟨hst, htr⟩ := tracked_standard c' hc'
        simp only [postExport, Route.communities, Option.map_some, Option.getD_some, hsend,
          hebgp, dropNonTransitive, Bool.not_true, ite_false, ite_true]
        split
        · contradiction
        · split <;> simp only [contains_filter, hst, htr, Bool.and_true] <;>
            (rw [← hbits' c' hc']; simp only [Route.communities]; cases o.output.bgp <;> rfl)
      · simp [postExport, hnr', hpnr]
      · simp [postExport, hpr', hpproto]
      · simp [postExport, hgen']
      · obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.mp hb'
        have h1 : ob.asPath = x.asPath := by rw [← hpa, ← hasp']; simp [Route.asPath, hob]
        rw [← h1]
        simp [postExport, Route.asPath, hebgp, hob]
      · simp [postExport, Route.nextHopIp?, hnh', hpn, hebgp]
      · simp [postExport, hnet', hpnet]

theorem export_ok {c : Configuration} {s : Bgp.Session} {x : Route} {P : RoutingPolicy}
    (hP : c.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    (hok : callOk c (defaultNames c) policyFuel false P = true) :
    ∃ y, exportRoute c s x = .ok y := by
  unfold exportRoute
  cases hpre : preExport s x with
  | none => exact ⟨none, rfl⟩
  | some pre =>
    obtain ⟨o, ho⟩ := process_ok (ctx := policyContext c s .out x) (output := pre) hok
    simp only [hP, ho, bind, Except.bind, pure, Except.pure]
    split <;> exact ⟨_, rfl⟩

/-- **Import.** -/
theorem import_spec {c : Configuration} {s : Bgp.Session} {z : Route} {K : Bits} {P : RoutingPolicy}
    (hz : RtOk K z) (hnet : External z.network) (hcisco : useOutputAttributesFor c = false)
    {ip : Ip} (hnh : z.nextHop = .ip ip) (hloop : AsPath.containsAs z.asPath s.localAs = false)
    (hebgp : s.isEbgp = true)
    (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    {acc : Bool} {a : Bits} (habs : aProcess ⟨c, K⟩ P = some (acc, a)) {y : Option Route}
    (hi : importRoute c s z = .ok y) :
    (acc = false → y = none) ∧
    (acc = true → ∃ w, y = some w ∧ RtOk a w ∧ w.asPath = z.asPath ∧ w.nextHop = .ip ip ∧
      w.network = z.network) := by
  obtain ⟨hb, hbits, hnr, hproto, hgen⟩ := hz
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
  have hasp : z.asPath = attrs.asPath := by simp [Route.asPath, hattrs]
  unfold importRoute at hi
  simp only [hattrs, ← hasp, hloop, Route.nextHopIp?, hnh, hP, hebgp, Bool.false_eq_true,
    ite_false, ite_true] at hi
  simp only [bind, Except.bind] at hi
  split at hi
  · cases hi
  · rename_i o hproc
    simp only [pure, Except.pure, Except.ok.injEq] at hi
    have hctx : CtxOk ⟨c, K⟩ (policyContext c s .in z) := ⟨rfl, hcisco, rfl, hbits, hnet⟩
    obtain ⟨hacc, hbits', hnh', hasp', hb', hgen'⟩ :=
      process_abs hctx (fun c' hc' => by show _ = K c'; rw [← hbits c' hc']; simp [Route.communities, hattrs])
        (by simp) (by simp [hgen]) habs hproc
    have hnr' := process_nonRouting hproc
    have hpr' := process_protocol hproc
    have hnet' := process_network hproc
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · subst hf; rw [hacc] at hi; simp at hi; exact hi.symm
    · subst ht; rw [hacc] at hi; simp at hi
      refine ⟨_, hi.symm, ⟨hb', hbits', ?_, ?_, hgen'⟩, ?_, ?_, ?_⟩
      · rw [hnr']; exact hnr
      · rw [hpr']
      · rw [hasp']; simp [Route.asPath, hattrs]
      · rw [hnh']
      · rw [hnet']

theorem process_ne_error {ctx : Context} {P : RoutingPolicy} {out : Route} {e : String}
    (hok : callOk ctx.config (defaultNames ctx.config) policyFuel false P = true) :
    process ctx P out ≠ .error e := by
  obtain ⟨o, ho⟩ := process_ok (output := out) hok
  rw [ho]; intro h; cases h

theorem import_ok {c : Configuration} {s : Bgp.Session} {z : Route} {P : RoutingPolicy}
    {ip : Ip} (hnh : z.nextHop = .ip ip)
    (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hok : callOk c (defaultNames c) policyFuel false P = true) :
    ∃ y, importRoute c s z = .ok y := by
  unfold importRoute
  cases hb : z.bgp with
  | none => exact ⟨none, rfl⟩
  | some attrs =>
    simp only [Route.nextHopIp?, hnh, hP]
    split
    · exact ⟨none, rfl⟩
    · simp only [bind, Except.bind]
      split
      · rename_i e he
        exact absurd he (process_ne_error (ctx := policyContext c s .in z) hok)
      · exact ⟨_, rfl⟩

theorem preExport_props {s : Bgp.Session} {x : Route} {attrs : BgpAttrs} (hattrs : x.bgp = some attrs)
    (hebgp : s.isEbgp = true) {pre : Route} (h : preExport s x = some pre) :
    pre.communities = x.communities ∧ pre.asPath = x.asPath ∧
      pre.nextHop = .discard ∧ pre.network = x.network ∧ pre.bgp.isSome = true ∧
      pre.nonRouting = false ∧ pre.protocol = .bgp ∧ pre.generated = x.generated := by
  have hrc : preExport.reflectedClusterList s x attrs (attrs.receivedFrom == ReceivedFrom.self) =
      some #[] := by
    simp [preExport.reflectedClusterList, hebgp, pure]
  simp only [preExport, hattrs, hebgp, hrc, guard, bind, Option.bind, pure, failure] at h
  repeat (split at h; · cases h)
  simp at h
  subst h
  simp [Route.communities, Route.asPath, hattrs]

/-- **What an export sends**, when it sends something. -/
theorem export_some {c : Configuration} {s : Bgp.Session} {x : Route} {K : Bits} {P : RoutingPolicy}
    (hx : RtOk K x) (hnet : External x.network) (hcisco : useOutputAttributesFor c = false)
    (hP : c.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    (hebgp : s.isEbgp = true) (hsend : s.localEnd.af.capabilities.sendCommunity = true)
    {acc : Bool} {a : Bits} (habs : aProcess ⟨c, K⟩ P = some (acc, a)) {z : Route}
    (he : exportRoute c s x = .ok (some z)) :
    acc = true ∧ RtOk a z ∧ z.asPath = #[AsSet.single s.localAs] ++ x.asPath ∧
      z.nextHop = .ip s.localIp ∧ z.network = x.network := by
  obtain ⟨hb, hbits, hnr, hproto, hgen⟩ := hx
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
  unfold exportRoute at he
  cases hpre : preExport s x with
  | none => rw [hpre] at he; cases he
  | some pre =>
  obtain ⟨hpc, hpa, hpn, hpnet, hpb, hpnr, hpproto, hpgen⟩ := preExport_props hattrs hebgp hpre
  rw [hpre] at he
  simp only [hP] at he
  cases hproc : process (policyContext c s .out x) P pre with
  | error e => simp [hproc, bind, Except.bind] at he
  | ok o =>
    simp only [hproc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
    have hctx : CtxOk ⟨c, K⟩ (policyContext c s .out x) := ⟨rfl, hcisco, rfl, hbits, hnet⟩
    obtain ⟨hacc, hbits', hnh', hasp', hb', hgen'⟩ :=
      process_abs hctx (fun c hc => by rw [hpc]; exact hbits c hc) hpb (by rw [hpgen]; exact hgen)
        habs hproc
    have hnr' := process_nonRouting hproc
    have hpr' := process_protocol hproc
    have hnet' := process_network hproc
    cases acc with
    | false => rw [hacc] at he; simp at he
    | true =>
      rw [hacc] at he; simp at he
      subst he
      refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [postExport]
      · intro c' hc'
        obtain ⟨hst, htr⟩ := tracked_standard c' hc'
        simp only [postExport, Route.communities, Option.map_some, Option.getD_some, hsend,
          hebgp, dropNonTransitive, Bool.not_true, ite_false, ite_true]
        split
        · contradiction
        · split <;> simp only [contains_filter, hst, htr, Bool.and_true] <;>
            (rw [← hbits' c' hc']; simp only [Route.communities]; cases o.output.bgp <;> rfl)
      · simp [postExport, hnr', hpnr]
      · simp [postExport, hpr', hpproto]
      · simp [postExport, hgen']
      · obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.mp hb'
        have h1 : ob.asPath = x.asPath := by rw [← hpa, ← hasp']; simp [Route.asPath, hob]
        rw [← h1]
        simp [postExport, Route.asPath, hebgp, hob]
      · simp [postExport, Route.nextHopIp?, hnh', hpn, hebgp]
      · simp [postExport, hnet', hpnet]


theorem import_loop {c : Configuration} {s : Bgp.Session} {z : Route} (hb : z.bgp.isSome = true)
    (h : AsPath.containsAs z.asPath s.localAs = true) : importRoute c s z = .ok none := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
  have hasp : z.asPath = attrs.asPath := by simp [Route.asPath, hattrs]
  unfold importRoute
  simp [hattrs, ← hasp, h, pure, Except.pure]

end FatTree.Exits.K4.Trial
