import experiments.fattree.runs.trial.AnaSound

/-! # Export and import of a BGP route, taken apart -/

namespace FatTree.Paths.K4.Xfer
open LeanBatfish LeanBatfish.Policy

theorem export_parts {c : Configuration} {S : Bgp.Session} {r e : Route}
    (h : Bgp.exportRoute c S r = .ok (some e)) :
    ∃ pre pe o, Bgp.preExport S r = some pre ∧ c.routingPolicies.find? S.localEnd.af.exportPolicy = some pe ∧
      Policy.process (Bgp.policyContext c S .out r) pe pre = .ok o ∧ o.accepted = true ∧
      e = Bgp.postExport S r.nextHopIp? o.output := by
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport S r with
  | none => simp [hpre, pure, Except.pure] at h
  | some pre =>
    cases hpe : c.routingPolicies.find? S.localEnd.af.exportPolicy with
    | none => simp [hpre, hpe, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
    | some pe =>
      cases ho : Policy.process (Bgp.policyContext c S .out r) pe pre with
      | error err => simp [hpre, hpe, ho, bind, Except.bind] at h
      | ok o =>
        cases hacc : o.accepted
        · simp [hpre, hpe, ho, hacc, bind, Except.bind, pure, Except.pure] at h
        · simp [hpre, hpe, ho, hacc, bind, Except.bind, pure, Except.pure] at h
          exact ⟨pre, pe, o, rfl, rfl, ho, hacc, h.symm⟩

/-- The route an import builds before its policy. -/
def importBase (s : Bgp.Session) (r : Route) (attrs : BgpAttrs) (nhip : Ip) : Route :=
  { r with
    admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nhip
    protocol := if s.isEbgp then .bgp else .ibgp
    bgp := some { attrs with
      receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
      originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem import_parts {c : Configuration} {s : Bgp.Session} {r z : Route}
    (h : Bgp.importRoute c s r = .ok (some z)) :
    ∃ attrs nhip, r.bgp = some attrs ∧ Bgp.AsPath.containsAs attrs.asPath s.localAs = false ∧
      r.nextHopIp? = some nhip ∧
      ((s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none ∧ z = importBase s r attrs nhip) ∨
       ∃ pol o, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol ∧
         Policy.process (Bgp.policyContext c s .in r) pol (importBase s r attrs nhip) = .ok o ∧
         o.accepted = true ∧ z = o.output) := by
  unfold Bgp.importRoute at h
  cases hattrs : r.bgp with
  | none => simp [hattrs, pure, Except.pure] at h
  | some attrs =>
    cases hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs
    · cases hnh : r.nextHopIp? with
      | none => simp [hattrs, hloop, hnh, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        refine ⟨attrs, nhip, rfl, hloop, rfl, ?_⟩
        cases hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
        | none =>
          simp [hattrs, hloop, hnh, hpol, pure, Except.pure] at h
          exact Or.inl ⟨rfl, by rw [← h]; rfl⟩
        | some pol =>
          cases ho : Policy.process (Bgp.policyContext c s .in r) pol (importBase s r attrs nhip) with
          | error err =>
            simp [hattrs, hloop, hnh, hpol, bind, Except.bind, importBase] at h ho
            simp [ho] at h
          | ok o =>
            have ho' := ho
            simp only [importBase] at ho'
            simp [hattrs, hloop, hnh, hpol, bind, Except.bind, ho', pure, Except.pure] at h
            exact Or.inr ⟨pol, o, rfl, ho, h.1, h.2.symm⟩
    · simp [hattrs, hloop, pure, Except.pure] at h


theorem pre_facts {S : Bgp.Session} {r pre : Route} (h : Bgp.preExport S r = some pre) :
    pre.network = r.network ∧ pre.asPath = r.asPath ∧ pre.communities = r.communities ∧
    pre.nonRouting = false ∧ pre.generated = r.generated ∧ pre.nextHop = .discard ∧ pre.bgp.isSome = true := by
  unfold Bgp.preExport at h
  cases hb : r.bgp with
  | none => simp [hb] at h
  | some attrs =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    simp only [bind, Option.bind] at h
    repeat (split at h <;> try (simp_all; done))
    all_goals (simp only [pure, Option.some.injEq] at h; subst h)
    all_goals simp [Route.asPath, Route.communities, hb]


open FatTree.Paths.K4.Ana

theorem erase_network (x : Route) : (Erase x).network = x.network := rfl
theorem erase_generated (x : Route) : (Erase x).generated = x.generated := rfl
theorem erase_nonRouting (x : Route) : (Erase x).nonRouting = x.nonRouting := rfl
theorem erase_nextHop (x : Route) : (Erase x).nextHop = x.nextHop := rfl
theorem erase_asPath (x : Route) : (Erase x).asPath = x.asPath := by
  rcases x with ⟨⟩; rename_i bgp _ _ _ _; cases bgp <;> rfl
theorem erase_isSome (x : Route) : (Erase x).bgp.isSome = x.bgp.isSome := by
  rcases x with ⟨⟩; rename_i bgp _ _ _ _; cases bgp <;> rfl

/-- The trivial oracle. -/
def O0 : Oracle := ⟨fun _ => none, fun _ => none, fun _ => none⟩

theorem O0_ok (ctx : Context) : OracleOk O0 ctx := ⟨by simp [O0], by simp [O0], by simp [O0]⟩

theorem contains_filter {s : CommunitySet} {p : Community → Bool} {c : Community} :
    (s.filter p).contains c = true ↔ s.contains c = true ∧ p c = true := by
  simp [CommunitySet.filter, CommunitySet.contains, Array.contains_iff_mem, Array.mem_filter]

/-- A route the policies run on reads its own communities. -/
theorem post_comm (S : Bgp.Session) (nh : Option Ip) (o : Route) (hb : o.bgp.isSome = true)
    (hE : S.isEbgp = true) (hs : S.localEnd.af.capabilities.sendCommunity = true) (c : Community) :
    (Bgp.postExport S nh o).communities.contains c = true ↔
      o.communities.contains c = true ∧
      (S.localEnd.af.capabilities.sendExtendedCommunity = true ∨ c.isStandard = true) ∧
      c.isTransitive = true := by
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hb
  simp only [Bgp.postExport, hE, hs, hb', Route.communities, Option.map_some, Option.getD_some,
    Bgp.dropNonTransitive, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hx : S.localEnd.af.capabilities.sendExtendedCommunity <;>
    simp [contains_filter, and_assoc]

theorem post_asPath (S : Bgp.Session) (nh : Option Ip) (o : Route) (hE : S.isEbgp = true) :
    (Bgp.postExport S nh o).asPath = #[AsSet.single S.localAs] ++ o.asPath := by
  rcases o with ⟨⟩; rename_i bgp _ _ _ _
  cases bgp <;> simp [Bgp.postExport, hE, Route.asPath]


/-- **What a link makes of a route**, when the policies on the way are in the analysed fragment. -/
theorem xfer_facts {cu cv : Configuration} {s : Bgp.Session} {r z : Route} {K : List Community}
    (hT : Smt.transfer cu cv s r = .ok (some z)) (hE : s.isEbgp = true)
    (hUu : useOutputAttributesFor cu = false) (hUv : useOutputAttributesFor cv = false)
    (hEx : ∀ pe, cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy = some pe →
      (aCall cu O0 K policyFuel pe).isSome = true)
    (hIm : ∀ pol, s.localEnd.af.importPolicy.bind cv.routingPolicies.find? = some pol →
      (aCall cv O0 K policyFuel pol).isSome = true)
    (hS : s.reverse.localEnd.af.capabilities.sendCommunity = true) :
    z.network = r.network ∧ z.generated = r.generated ∧ z.nonRouting = false ∧ z.bgp.isSome = true ∧
    z.asPath = #[AsSet.single s.remoteAs] ++ r.asPath ∧ z.nextHop = .ip s.remoteIp ∧
    (∀ c, c.isStandard = true → r.communities.contains c = true → z.communities.contains c = true) ∧
    (∀ c, z.communities.contains c = true → r.communities.contains c = true ∨ c ∈ K) := by
  obtain ⟨e, hex, him⟩ := LeanBatfish.Model.PrefixProof.of_transfer hT
  obtain ⟨pre, pe, o, hpre, hpe, ho, hacc, he_def⟩ := export_parts hex
  obtain ⟨pn, pa, pc, pnr, pg, pnh, pb⟩ := pre_facts hpre
  have hE' : s.reverse.isEbgp = true := hE
  obtain ⟨r1, _, _, he1, hc1⟩ := process_res (ctx := Bgp.policyContext cu s.reverse .out r) (O := O0) (K := K)
    (hEx pe hpe) (O0_ok _) (by simp [Bgp.policyContext, hUu]) (by simp [Bgp.policyContext])
    (by simp [Bgp.policyContext, pc]) ho
  have ob : o.output.bgp.isSome = true := by rw [← erase_isSome, he1, erase_isSome]; exact pb
  -- the exported route
  have enet : e.network = r.network := by
    simp only [he_def, Bgp.postExport]; rw [← erase_network o.output, he1, erase_network, pn]
  have egen : e.generated = r.generated := by
    simp only [he_def, Bgp.postExport]; rw [← erase_generated o.output, he1, erase_generated, pg]
  have enr : e.nonRouting = false := by
    simp only [he_def, Bgp.postExport]; rw [← erase_nonRouting o.output, he1, erase_nonRouting, pnr]
  have epath : e.asPath = #[AsSet.single s.remoteAs] ++ r.asPath := by
    rw [he_def, post_asPath _ _ _ hE', ← erase_asPath o.output, he1, erase_asPath, pa]; rfl
  have enh : e.nextHop = .ip s.remoteIp := by
    have : o.output.nextHop = .discard := by rw [← erase_nextHop o.output, he1, erase_nextHop, pnh]
    simp [he_def, Bgp.postExport, this, Route.nextHopIp?, hE', Bgp.Session.reverse, hE]
  have ecomm := post_comm s.reverse r.nextHopIp? o.output ob hE' hS
  -- the import
  obtain ⟨attrs, nhip, hattrs, _, hnh, himp⟩ := import_parts him
  have hnhip : nhip = s.remoteIp := by
    simp only [Route.nextHopIp?, enh, Option.some.injEq] at hnh; exact hnh.symm
  subst hnhip
  have bnet : (importBase s e attrs s.remoteIp).network = r.network := enet
  have bfacts : Erase z = Erase (importBase s e attrs s.remoteIp) ∧
      CommOk (importBase s e attrs s.remoteIp) K z := by
    rcases himp with ⟨_, rfl⟩ | ⟨pol, o2, hpol, ho2, _, rfl⟩
    · exact ⟨rfl, fun c h => h, fun c h => Or.inl h⟩
    · obtain ⟨_, _, _, h1, h2⟩ := process_res (ctx := Bgp.policyContext cv s .in e) (O := O0) (K := K)
        (hIm pol hpol) (O0_ok _) (by simp [Bgp.policyContext, hUv]) (by simp [Bgp.policyContext])
        (by simp [Bgp.policyContext, importBase, Route.communities, hattrs]) ho2
      exact ⟨h1, h2⟩
  obtain ⟨hz1, hz2, hz3⟩ := bfacts
  have bcomm : (importBase s e attrs s.remoteIp).communities = e.communities := by
    simp [importBase, Route.communities, hattrs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← erase_network z, hz1, erase_network]; exact enet
  · rw [← erase_generated z, hz1, erase_generated]; exact egen
  · rw [← erase_nonRouting z, hz1, erase_nonRouting]; exact enr
  · rw [← erase_isSome z, hz1, erase_isSome]; simp [importBase]
  · rw [← erase_asPath z, hz1, erase_asPath, ← epath]; simp [importBase, Route.asPath, hattrs]
  · rw [← erase_nextHop z, hz1, erase_nextHop]; rfl
  · intro c hst hc
    apply hz2
    rw [bcomm, he_def, ecomm]
    refine ⟨hc1.1 c (by rw [pc]; exact hc), Or.inr hst, ?_⟩
    cases c <;> simp_all [Community.isStandard, Community.isTransitive]
  · intro c hc
    rcases hz3 c hc with h | h
    · rw [bcomm, he_def, ecomm] at h
      rcases hc1.2 c h.1 with h' | h'
      · exact Or.inl (by rw [← pc]; exact h')
      · exact Or.inr h'
    · exact Or.inr h


theorem pre_some {S : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs)
    (hE : S.isEbgp = true) (hm : S.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) : ∃ pre, Bgp.preExport S r = some pre := by
  unfold Bgp.preExport
  simp [hb, hE, hm, hna, hne, Bgp.allowAsPathOut, guard, Bgp.preExport.reflectedClusterList]

theorem export_of {c : Configuration} {S : Bgp.Session} {r pre : Route} {pe : RoutingPolicy} {o : Outcome}
    (hpre : Bgp.preExport S r = some pre) (hpe : c.routingPolicies.find? S.localEnd.af.exportPolicy = some pe)
    (ho : Policy.process (Bgp.policyContext c S .out r) pe pre = .ok o) (hacc : o.accepted = true) :
    Bgp.exportRoute c S r = .ok (some (Bgp.postExport S r.nextHopIp? o.output)) := by
  unfold Bgp.exportRoute
  simp [hpre, hpe, ho, hacc, bind, Except.bind, pure, Except.pure]

theorem import_of {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} {nhip : Ip}
    {pol : RoutingPolicy} {o : Outcome} (hb : r.bgp = some attrs)
    (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false) (hnh : r.nextHopIp? = some nhip)
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (ho : Policy.process (Bgp.policyContext c s .in r) pol (importBase s r attrs nhip) = .ok o)
    (hacc : o.accepted = true) : Bgp.importRoute c s r = .ok (some o.output) := by
  have ho' := ho
  simp only [importBase] at ho'
  unfold Bgp.importRoute
  simp [hb, hloop, hnh, hpol, ho', hacc, bind, Except.bind, pure, Except.pure]


theorem export_facts {cu : Configuration} {S : Bgp.Session} {r e : Route} {K : List Community}
    (hex : Bgp.exportRoute cu S r = .ok (some e)) (hE : S.isEbgp = true)
    (hUu : useOutputAttributesFor cu = false)
    (hEx : ∀ pe, cu.routingPolicies.find? S.localEnd.af.exportPolicy = some pe →
      (aCall cu O0 K policyFuel pe).isSome = true) :
    e.bgp.isSome = true ∧ e.asPath = #[AsSet.single S.localAs] ++ r.asPath ∧ e.nextHop = .ip S.localIp := by
  obtain ⟨pre, pe, o, hpre, hpe, ho, hacc, he_def⟩ := export_parts hex
  obtain ⟨pn, pa, pc, pnr, pg, pnh, pb⟩ := pre_facts hpre
  obtain ⟨r1, _, _, he1, hc1⟩ := process_res (ctx := Bgp.policyContext cu S .out r) (O := O0) (K := K)
    (hEx pe hpe) (O0_ok _) (by simp [Bgp.policyContext, hUu]) (by simp [Bgp.policyContext])
    (by simp [Bgp.policyContext, pc]) ho
  refine ⟨by simp [he_def, Bgp.postExport], ?_, ?_⟩
  · rw [he_def, post_asPath _ _ _ hE, ← erase_asPath o.output, he1, erase_asPath, pa]
  · have : o.output.nextHop = .discard := by rw [← erase_nextHop o.output, he1, erase_nextHop, pnh]
    simp [he_def, Bgp.postExport, this, Route.nextHopIp?, hE]


theorem import_of_none {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} {nhip : Ip}
    (hb : r.bgp = some attrs)
    (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false) (hnh : r.nextHopIp? = some nhip)
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none) :
    Bgp.importRoute c s r = .ok (some (importBase s r attrs nhip)) := by
  unfold Bgp.importRoute
  simp [hb, hloop, hnh, hpol, pure, Except.pure, importBase]

end FatTree.Paths.K4.Xfer
