import experiments.fattree.runs.trial.FrameProof

/-!
# The steps of sending a route over a session
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning FatTree

theorem export_parts {c : Configuration} {s : Bgp.Session} {r e : Route}
    (he : Bgp.exportRoute c s r = .ok (some e)) :
    ∃ pre pol o, Bgp.preExport s r = some pre ∧
      c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
      Policy.process (Bgp.policyContext c s .out r) pol pre = .ok o ∧ o.accepted = true ∧
      e = Bgp.postExport s r.nextHopIp? o.output := by
  unfold Bgp.exportRoute at he
  split at he
  · rename_i pre hpre
    simp only [] at he
    split at he
    · rename_i pol hpol
      obtain ⟨o, ho, he⟩ := bind_ok he
      split at he
      · simp [pure, Except.pure] at he
      · rename_i hacc
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at he
        exact ⟨pre, pol, o, hpre, hpol, ho, by simpa using hacc, he.symm⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at he
  · simp [pure, Except.pure] at he

theorem preExport_parts {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.asPath = r.asPath ∧ communitiesOf pre = communitiesOf r ∧ pre.generated = r.generated ∧
      pre.nonRouting = false ∧ pre.bgp.isSome = true ∧
      pre.protocol = (if s.isEbgp then .bgp else .ibgp) := by
  unfold Bgp.preExport at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · rename_i attrs hattrs
    simp only [guard, failure, pure] at h
    repeat' (split at h <;> try (simp_all; done))
    all_goals (simp only [Option.some.injEq] at h; subst h; simp_all [Route.asPath, communitiesOf])

theorem import_parts {c : Configuration} {s : Bgp.Session} {e z : Route}
    (hz : Bgp.importRoute c s e = .ok (some z)) :
    ∃ attrs nhip, e.bgp = some attrs ∧
      let b : Route := { e with
        admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp),
        nextHop := .ip nhip, protocol := if s.isEbgp then .bgp else .ibgp
        bgp := some { attrs with
          receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
          originMechanism := .learned
          receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }
      ((s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none ∧ z = b) ∨
        ∃ pol o, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol ∧
        Policy.process (Bgp.policyContext c s .in e) pol b = .ok o ∧ o.accepted = true ∧
        z = o.output) := by
  unfold Bgp.importRoute at hz
  split at hz
  · rename_i attrs hattrs
    simp only [] at hz
    split at hz
    · simp [pure, Except.pure] at hz
    · split at hz
      · rename_i nhip _
        refine ⟨attrs, nhip, hattrs, ?_⟩
        simp only [] at hz ⊢
        split at hz
        · rename_i hnone
          left
          simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hz
          exact ⟨hnone, hz.symm⟩
        · rename_i pol hpol
          right
          obtain ⟨o, ho, hz⟩ := bind_ok hz
          simp only [pure, Except.pure, Except.ok.injEq] at hz
          split at hz
          · rename_i hacc
            exact ⟨pol, o, hpol, ho, hacc, (Option.some.inj hz).symm⟩
          · cases hz
      · simp [throw, throwThe, MonadExceptOf.throw] at hz
  · simp [pure, Except.pure] at hz

theorem import_facts {c : Configuration} {s : Bgp.Session} {e z : Route}
    (hz : Bgp.importRoute c s e = .ok (some z)) :
    ∃ b nhip, b.asPath = e.asPath ∧ communitiesOf b = communitiesOf e ∧
      b.nonRouting = e.nonRouting ∧ b.protocol = (if s.isEbgp then .bgp else .ibgp) ∧
      b.bgp.isSome = true ∧ b.generated = e.generated ∧ e.nextHopIp? = some nhip ∧
      b.nextHop = .ip nhip ∧ Bgp.AsPath.containsAs e.asPath s.localAs = false ∧
      ((s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none ∧ z = b) ∨ ∃ pol o, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol ∧
        Policy.process (Bgp.policyContext c s .in e) pol b = .ok o ∧ o.accepted = true ∧
        z = o.output) := by
  unfold Bgp.importRoute at hz
  split at hz
  · rename_i attrs hattrs
    simp only [] at hz
    split at hz
    · simp [pure, Except.pure] at hz
    · rename_i hloop
      split at hz
      · rename_i nhip hnh
        refine ⟨{ e with
          admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp),
          nextHop := .ip nhip, protocol := if s.isEbgp then .bgp else .ibgp
          bgp := some { attrs with
            receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
            originMechanism := .learned
            receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } },
          nhip, by simp [Route.asPath, hattrs], by simp [communitiesOf, hattrs], rfl, rfl,
          rfl, rfl, hnh, rfl, by simpa [Route.asPath, hattrs] using hloop, ?_⟩
        try simp only [] at hz
        split at hz
        · rename_i hnone
          left
          simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hz
          exact ⟨hnone, hz.symm⟩
        · rename_i pol hpol
          right
          obtain ⟨o, ho, hz⟩ := bind_ok hz
          simp only [pure, Except.pure, Except.ok.injEq] at hz
          split at hz
          · rename_i hacc
            exact ⟨pol, o, hpol, ho, hacc, (Option.some.inj hz).symm⟩
          · cases hz
      · simp [throw, throwThe, MonadExceptOf.throw] at hz
  · simp [pure, Except.pure] at hz

end FatTree.Paths.K4.Trial
