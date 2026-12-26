import experiments.fattree.runs.trial.Comms

/-!
# What the policies' writes do to a route
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-- The memberships after the writes `es`, from the memberships `ν0` of the communities the
policy reads and `cur` of the output route it starts from. -/
def commsAfter (ν0 cur : Community → Bool) : List Eff → Community → Bool
  | [] => cur
  | .comm cs :: es => commsAfter ν0 (fun x => ν0 x || cs.contains x) es
  | _ :: es => commsAfter ν0 cur es

theorem applyEffs_cons (orig : CommunitySet) (o : Route) (e : Eff) (es : List Eff) :
    applyEffs orig o (e :: es) = applyEffs orig (applyEff orig o e) es := rfl

theorem applyEff_frame (orig : CommunitySet) (o : Route) (e : Eff) :
    (applyEff orig o e).network = o.network ∧ (applyEff orig o e).nextHop = o.nextHop ∧
    (applyEff orig o e).generated = o.generated ∧ (applyEff orig o e).nonRouting = o.nonRouting ∧
    (applyEff orig o e).protocol = o.protocol ∧ (applyEff orig o e).bgp.isSome = o.bgp.isSome ∧
    (applyEff orig o e).asPath = o.asPath := by
  cases e <;> cases hb : o.bgp <;> simp [applyEff, Route.modifyBgp, Route.asPath, hb]

theorem applyEffs_frame (orig : CommunitySet) : ∀ (es : List Eff) (o : Route),
    (applyEffs orig o es).network = o.network ∧ (applyEffs orig o es).nextHop = o.nextHop ∧
    (applyEffs orig o es).generated = o.generated ∧
    (applyEffs orig o es).nonRouting = o.nonRouting ∧
    (applyEffs orig o es).protocol = o.protocol ∧
    (applyEffs orig o es).bgp.isSome = o.bgp.isSome ∧
    (applyEffs orig o es).asPath = o.asPath
  | [], o => by simp [applyEffs]
  | e :: es, o => by
    rw [applyEffs_cons]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := applyEffs_frame orig es (applyEff orig o e)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := applyEff_frame orig o e
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6,
      h7.trans g7⟩

theorem applyEffs_comms (hq : QsortMem) (orig : CommunitySet) : ∀ (es : List Eff) (o : Route),
    o.bgp.isSome = true → ∀ x, (applyEffs orig o es).communities.contains x =
      commsAfter orig.contains o.communities.contains es x
  | [], o, _, x => rfl
  | e :: es, o, hb, x => by
    rw [applyEffs_cons]
    have hb' : (applyEff orig o e).bgp.isSome = true := (applyEff_frame orig o e).2.2.2.2.2.1 ▸ hb
    rw [applyEffs_comms hq orig es _ hb' x]
    obtain ⟨attrs, ha⟩ := Option.isSome_iff_exists.mp hb
    cases e with
    | comm cs =>
      simp only [commsAfter]
      congr 1
      funext y
      simp [applyEff, Route.modifyBgp, Route.communities, ha, contains_addComms hq]
    | _ =>
      simp only [commsAfter]
      first
        | rfl
        | (congr 1; funext y; simp [applyEff, Route.modifyBgp, Route.communities, ha])

/-- The policy `pol` of a Cisco-style configuration `c`, in the fragment and reading no prefix
list, evaluated from the memberships of the route it reads. -/
theorem process_view {c : Configuration} {ctx : Context} (hcfg : ctx.config = c)
    (hu : ctx.useOutputAttributes = false) (hk : ctx.outputKind = .bgp) {pol : RoutingPolicy}
    (hf : (fr c policyFuel).call pol = true) (hfp : (frP c [] policyFuel).call pol = true)
    (out : Route) :
    ∃ res es, (ab c (fun y => ctx.original.communities.contains y) (fun _ => false)
        policyFuel).call pol = some (res, es) ∧
      process ctx pol out = .ok ⟨res.value, applyEffs ctx.original.communities out es⟩ := by
  let ν := fun y => ctx.original.communities.contains y
  let π : BooleanExpr → Bool := fun e => match e with
    | .matchPrefixSet (.named n) => match c.routeFilterLists.find? n with
      | some l => l.permits ctx.original.network
      | none => false
    | .matchPrefixSet (.explicit sp) => sp.containsPrefix ctx.original.network
    | .matchProtocol ps => ps.contains ctx.original.protocol
    | _ => false
  have hc : CtxOk c ν π ctx := ⟨hcfg, hu, hk, fun _ => rfl, fun n l hl => by simp [π, hl],
    fun _ => rfl, fun _ => rfl⟩
  obtain ⟨⟨res, es⟩, h⟩ := Option.isSome_iff_exists.mp ((ab_isSome c ν π policyFuel).2.1 pol hf)
  have heq := (ab_congr_pi c ν [] π (fun _ => false) (by simp) policyFuel).2.1 pol hfp
  refine ⟨res, es, heq ▸ h, process_ab hc h⟩

theorem export_view {c : Configuration} {s : Bgp.Session} {r x : Route}
    (hcis : useOutputAttributesFor c = false) {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hf : (fr c policyFuel).call pol = true) (hfp : (frP c [] policyFuel).call pol = true)
    (h : Bgp.exportRoute c s r = .ok (some x)) :
    ∃ pre, Bgp.preExport s r = some pre ∧ ∃ res es,
      (ab c (fun y => r.communities.contains y) (fun _ => false) policyFuel).call pol =
        some (res, es) ∧ res.value = true ∧
      x = Bgp.postExport s r.nextHopIp? (applyEffs r.communities pre es) := by
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport s r with
  | none => rw [hpre] at h; simp [pure, Except.pure] at h
  | some pre =>
    rw [hpre] at h
    simp only [hpol] at h
    obtain ⟨res, es, hab, hproc⟩ := process_view (ctx := Bgp.policyContext c s .out r) rfl hcis rfl
      hf hfp pre
    simp only [bind, Except.bind, hproc] at h
    refine ⟨pre, rfl, res, es, hab, ?_⟩
    split at h
    · simp [pure, Except.pure] at h
    · rename_i hv
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hv
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      exact ⟨by simpa using hv, h.symm⟩

theorem export_of_view {c : Configuration} {s : Bgp.Session} {r pre : Route}
    (hcis : useOutputAttributesFor c = false) {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hf : (fr c policyFuel).call pol = true) (hfp : (frP c [] policyFuel).call pol = true)
    (hpre : Bgp.preExport s r = some pre) {res : Result} {es : List Eff}
    (hab : (ab c (fun y => r.communities.contains y) (fun _ => false) policyFuel).call pol =
        some (res, es)) (hv : res.value = true) :
    Bgp.exportRoute c s r = .ok (some (Bgp.postExport s r.nextHopIp? (applyEffs r.communities pre es))) := by
  obtain ⟨res', es', hab', hproc⟩ := process_view (ctx := Bgp.policyContext c s .out r) rfl hcis
    rfl hf hfp pre
  have : (res', es') = (res, es) := by
    have := hab'.symm.trans hab
    simpa using this
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  unfold Bgp.exportRoute
  simp only [hpre, hpol, bind, Except.bind, hproc, hv]
  rfl

/-- The route an import builds before its policy. -/
def importB (s : Bgp.Session) (r : Route) (attrs : BgpAttrs) (nhip : Ip) : Route :=
  let proto : RoutingProtocol := if s.isEbgp then .bgp else .ibgp
  { r with
    admin := Bgp.adminCost s.localEnd.process proto, nextHop := .ip nhip, protocol := proto
    bgp := some { attrs with
      receivedFrom := .ip s.remoteIp, srcProtocol := some proto, originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem import_view {c : Configuration} {s : Bgp.Session} {r y : Route}
    (hcis : useOutputAttributesFor c = false) {pol : RoutingPolicy}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hf : (fr c policyFuel).call pol = true) (hfp : (frP c [] policyFuel).call pol = true)
    (h : Bgp.importRoute c s r = .ok (some y)) :
    ∃ attrs nhip, r.bgp = some attrs ∧ Bgp.AsPath.containsAs attrs.asPath s.localAs = false ∧
      r.nextHopIp? = some nhip ∧ ∃ res es,
      (ab c (fun z => r.communities.contains z) (fun _ => false) policyFuel).call pol =
        some (res, es) ∧ res.value = true ∧
      y = applyEffs r.communities (importB s r attrs nhip) es := by
  unfold Bgp.importRoute at h
  cases hb : r.bgp with
  | none => rw [hb] at h; simp [pure, Except.pure] at h
  | some attrs =>
    rw [hb] at h
    simp only at h
    split at h
    · simp [pure, Except.pure] at h
    · rename_i hpath
      cases hn : r.nextHopIp? with
      | none => rw [hn] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        rw [hn] at h
        simp only [hpol] at h
        obtain ⟨res, es, hab, hproc⟩ := process_view (ctx := Bgp.policyContext c s .in r) rfl hcis
          rfl hf hfp (importB s r attrs nhip)
        simp only [bind, Except.bind] at h
        unfold importB at hproc
        rw [hproc] at h
        refine ⟨attrs, nhip, rfl, by simpa using hpath, rfl, res, es, hab, ?_⟩
        simp only [pure, Except.pure, Except.ok.injEq] at h
        split at h
        · rename_i hv
          simp only [Option.some.injEq] at h
          exact ⟨hv, by rw [← h]; rfl⟩
        · cases h

theorem import_of_view {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs}
    {nhip : Ip} (hcis : useOutputAttributesFor c = false) {pol : RoutingPolicy}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hf : (fr c policyFuel).call pol = true) (hfp : (frP c [] policyFuel).call pol = true)
    (hb : r.bgp = some attrs) (hpath : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    (hn : r.nextHopIp? = some nhip) {res : Result} {es : List Eff}
    (hab : (ab c (fun z => r.communities.contains z) (fun _ => false) policyFuel).call pol =
        some (res, es)) (hv : res.value = true) :
    Bgp.importRoute c s r = .ok (some (applyEffs r.communities (importB s r attrs nhip) es)) := by
  obtain ⟨res', es', hab', hproc⟩ := process_view (ctx := Bgp.policyContext c s .in r) rfl hcis
    rfl hf hfp (importB s r attrs nhip)
  have : (res', es') = (res, es) := by
    have := hab'.symm.trans hab
    simpa using this
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  unfold Bgp.importRoute
  unfold importB at hproc
  simp only [hb, hpath, hn, hpol, bind, Except.bind, hproc, hv]
  rfl

/-! ## Pre- and post-export -/

theorem preExport_view {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    ∃ attrs, r.bgp = some attrs ∧ pre.communities = r.communities ∧ pre.asPath = r.asPath ∧
      pre.nextHop = .discard ∧ pre.nonRouting = false ∧ pre.generated = r.generated ∧
      pre.network = r.network ∧ pre.bgp.isSome = true := by
  unfold Bgp.preExport at h
  cases hb : r.bgp with
  | none => simp [hb, bind, Option.bind] at h
  | some attrs =>
    simp only [hb, bind, Option.bind, guard, failure] at h
    refine ⟨attrs, rfl, ?_⟩
    repeat' split at h
    all_goals (try simp at h)
    all_goals (try (obtain rfl := h; simp [Route.communities, Route.asPath, hb]))

theorem contains_filter {s : CommunitySet} {q : Community → Bool} {y : Community} (hy : q y = true) :
    (s.filter q).contains y = s.contains y := by
  unfold CommunitySet.filter CommunitySet.contains
  rw [Bool.eq_iff_iff]
  simp only [Array.contains_iff_mem, Array.mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩

theorem postExport_view (s : Bgp.Session) (nh : Option Ip) (o : Route) (hb : o.bgp.isSome = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = true) (heb : s.isEbgp = true) :
    let x := Bgp.postExport s nh o
    (∀ y, y.isStandard = true → (Bgp.postExport s nh o).communities.contains y =
      o.communities.contains y) ∧
    x.asPath = #[AsSet.single s.localAs] ++ o.asPath ∧
    x.nonRouting = o.nonRouting ∧ x.generated = o.generated ∧ x.network = o.network ∧
    x.bgp.isSome = true ∧ x.nextHopIp? = some (match o.nextHopIp? with
      | some ip => ip
      | none => s.localIp) := by
  obtain ⟨attrs, ha⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : y.isTransitive = true := by cases y <;> simp_all [Community.isStandard, Community.isTransitive]
    simp only [Bgp.postExport, Route.communities, ha, Option.map_some, Option.getD_some, hsc,
      heb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bgp.dropNonTransitive]
    split
    · rw [contains_filter ht, contains_filter hy]
    · rw [contains_filter ht]
  · simp [Bgp.postExport, Route.asPath, ha, heb]
  · simp [Bgp.postExport]
  · simp [Bgp.postExport]
  · simp [Bgp.postExport]
  · simp [Bgp.postExport]
  · unfold Bgp.postExport
    cases hn : o.nextHopIp? with
    | none => simp [hn, heb, Route.nextHopIp?]
    | some ip =>
      simp only [hn]
      simp only [Route.nextHopIp?] at hn ⊢
      exact hn

theorem preExport_some {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs)
    (heb : s.isEbgp = true) (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false)
    (hpath : Bgp.allowAsPathOut attrs.asPath s.remoteAs s.localEnd.af.capabilities.allowRemoteAsOut = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut ≠ .exceptReceivedFrom) :
    (Bgp.preExport s r).isSome = true := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  have hm : (s.localEnd.af.capabilities.allowRemoteAsOut == .exceptReceivedFrom) = false := by
    simpa using hmode
  simp [hb, bind, Option.bind, guard, hna, hne, heb, hpath, hm, pure]

/-- `process_view` for policies that read the prefix lists `A`, whose results on the route are
given by `πv`. -/
theorem process_viewA {c : Configuration} {ctx : Context} (hcfg : ctx.config = c)
    (hu : ctx.useOutputAttributes = false) (hk : ctx.outputKind = .bgp) {pol : RoutingPolicy}
    {A : List String} (πv : BooleanExpr → Bool)
    (hπ : ∀ n ∈ A, πv (.matchPrefixSet (.named n)) = match c.routeFilterLists.find? n with
      | some l => l.permits ctx.original.network
      | none => false)
    (hf : (fr c policyFuel).call pol = true) (hfp : (frP c A policyFuel).call pol = true)
    (out : Route) :
    ∃ res es, (ab c (fun y => ctx.original.communities.contains y) πv policyFuel).call pol =
        some (res, es) ∧
      process ctx pol out = .ok ⟨res.value, applyEffs ctx.original.communities out es⟩ := by
  let ν := fun y => ctx.original.communities.contains y
  let π : BooleanExpr → Bool := fun e => match e with
    | .matchPrefixSet (.named n) => match c.routeFilterLists.find? n with
      | some l => l.permits ctx.original.network
      | none => false
    | .matchPrefixSet (.explicit sp) => sp.containsPrefix ctx.original.network
    | .matchProtocol ps => ps.contains ctx.original.protocol
    | _ => false
  have hc : CtxOk c ν π ctx := ⟨hcfg, hu, hk, fun _ => rfl, fun n l hl => by simp [π, hl],
    fun _ => rfl, fun _ => rfl⟩
  obtain ⟨⟨res, es⟩, h⟩ := Option.isSome_iff_exists.mp ((ab_isSome c ν π policyFuel).2.1 pol hf)
  have heq := (ab_congr_pi c ν A π πv (fun n hn => (hπ n hn).symm) policyFuel).2.1 pol hfp
  refine ⟨res, es, heq ▸ h, process_ab hc h⟩

theorem import_viewA {c : Configuration} {s : Bgp.Session} {r y : Route}
    (hcis : useOutputAttributesFor c = false) {pol : RoutingPolicy}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    {A : List String} (πv : BooleanExpr → Bool)
    (hπ : ∀ n ∈ A, πv (.matchPrefixSet (.named n)) = match c.routeFilterLists.find? n with
      | some l => l.permits r.network
      | none => false)
    (hf : (fr c policyFuel).call pol = true) (hfp : (frP c A policyFuel).call pol = true)
    (h : Bgp.importRoute c s r = .ok (some y)) :
    ∃ attrs nhip, r.bgp = some attrs ∧ Bgp.AsPath.containsAs attrs.asPath s.localAs = false ∧
      r.nextHopIp? = some nhip ∧ ∃ res es,
      (ab c (fun z => r.communities.contains z) πv policyFuel).call pol = some (res, es) ∧
      res.value = true ∧ y = applyEffs r.communities (importB s r attrs nhip) es := by
  unfold Bgp.importRoute at h
  cases hb : r.bgp with
  | none => rw [hb] at h; simp [pure, Except.pure] at h
  | some attrs =>
    rw [hb] at h
    simp only at h
    split at h
    · simp [pure, Except.pure] at h
    · rename_i hpath
      cases hn : r.nextHopIp? with
      | none => rw [hn] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        rw [hn] at h
        simp only [hpol] at h
        obtain ⟨res, es, hab, hproc⟩ := process_viewA (ctx := Bgp.policyContext c s .in r) rfl hcis
          rfl πv hπ hf hfp (importB s r attrs nhip)
        simp only [bind, Except.bind] at h
        unfold importB at hproc
        rw [hproc] at h
        refine ⟨attrs, nhip, rfl, by simpa using hpath, rfl, res, es, hab, ?_⟩
        simp only [pure, Except.pure, Except.ok.injEq] at h
        split at h
        · rename_i hv
          simp only [Option.some.injEq] at h
          exact ⟨hv, by rw [← h]; rfl⟩
        · cases h

theorem import_of_viewA {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs}
    {nhip : Ip} (hcis : useOutputAttributesFor c = false) {pol : RoutingPolicy}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    {A : List String} (πv : BooleanExpr → Bool)
    (hπ : ∀ n ∈ A, πv (.matchPrefixSet (.named n)) = match c.routeFilterLists.find? n with
      | some l => l.permits r.network
      | none => false)
    (hf : (fr c policyFuel).call pol = true) (hfp : (frP c A policyFuel).call pol = true)
    (hb : r.bgp = some attrs) (hpath : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    (hn : r.nextHopIp? = some nhip) {res : Result} {es : List Eff}
    (hab : (ab c (fun z => r.communities.contains z) πv policyFuel).call pol = some (res, es))
    (hv : res.value = true) :
    Bgp.importRoute c s r = .ok (some (applyEffs r.communities (importB s r attrs nhip) es)) := by
  obtain ⟨res', es', hab', hproc⟩ := process_viewA (ctx := Bgp.policyContext c s .in r) rfl hcis
    rfl πv hπ hf hfp (importB s r attrs nhip)
  have : (res', es') = (res, es) := by
    have := hab'.symm.trans hab
    simpa using this
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  unfold Bgp.importRoute
  unfold importB at hproc
  simp only [hb, hpath, hn, hpol, bind, Except.bind, hproc, hv]
  rfl

end FatTree.Exits.K40.Trial
