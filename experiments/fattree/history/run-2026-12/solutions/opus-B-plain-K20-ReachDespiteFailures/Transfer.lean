import experiments.fattree.runs.trial.AcceptAll

/-! A route sent over an eBGP session of the fat tree, exported and imported. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- What we know of a route imported from a route `r` over `s` (seen from the receiver). -/
structure Imported (s : Bgp.Session) (r y : Route) : Prop where
  bgp : ∃ ya, y.bgp = some ya ∧ ya.asPath = #[AsSet.single s.remoteAs] ++ r.asPath ∧
    ya.weight = 0 ∧ ya.localPreference = 100 ∧ ya.originMechanism = .learned ∧
    ya.receivedFrom = .ip s.remoteIp
  comm : r.communities = {} → y.communities = {}
  proto : y.protocol = .bgp
  gen : y.generated = r.generated
  net : y.network = r.network
  noLoop : Bgp.AsPath.containsAs (#[AsSet.single s.remoteAs] ++ r.asPath) s.localAs = false
  nh : y.nextHop = .ip s.remoteIp

theorem transfer {c c' : Configuration} {s : Bgp.Session} {r x y : Route}
    (hebgp : s.isEbgp = true) (himpPol : s.localEnd.af.importPolicy = none)
    (hpol : ∀ P, c.routingPolicies.find? s.remoteEnd.af.exportPolicy = some P →
      isAcceptAll c P = true)
    (hexp : Bgp.exportRoute c s.reverse r = .ok (some x))
    (himp : Bgp.importRoute c' s x = .ok (some y)) : Imported s r y := by
  unfold Bgp.exportRoute at hexp
  split at hexp
  next _ pre hpre =>
    simp only [] at hexp
    split at hexp
    next P hP =>
      have hacc := hpol P (by simpa [Bgp.Session.reverse] using hP)
      have hproc := process_acceptAll (ctx := Bgp.policyContext c s.reverse .out r) hacc pre
      rw [hproc] at hexp
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
        Bool.not_true, Bool.false_eq_true, ite_false] at hexp
      subst hexp
      cases hrb : r.bgp with
      | none => simp [Bgp.preExport, hrb] at hpre
      | some ra =>
        have hpre2 : (∃ pa, pre.bgp = some pa ∧ pa.asPath = ra.asPath ∧ pa.communities = ra.communities) ∧
            pre.network = r.network ∧ pre.generated = r.generated ∧ pre.nextHop = .discard := by
          simp [Bgp.preExport, hrb, hebgp, Bgp.Session.reverse, guard, Bgp.preExport.reflectedClusterList] at hpre
          repeat' split at hpre
          all_goals simp [failure, Option.bind] at hpre
          all_goals (subst hpre; simp)
        obtain ⟨⟨pa, hpa, hpa1, hpa2⟩, hpn, hpg, hpnh⟩ := hpre2
        unfold Bgp.importRoute at himp
        simp only [Bgp.postExport, hpa, Option.getD_some, hebgp, Bgp.Session.reverse, Route.nextHopIp?, hpnh, ite_true] at himp
        split at himp
        · simp [pure, Except.pure] at himp
        · rename_i hloop
          simp only [himpPol, Option.bind_none, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at himp
          subst himp
          have hra : r.asPath = ra.asPath := by simp [Route.asPath, hrb]
          refine ⟨⟨_, rfl, by simp [hpa1, hra], rfl, rfl, rfl, rfl⟩, ?_, rfl, hpg, hpn, ?_, rfl⟩
          · intro hc
            have : ra.communities = {} := by simpa [Route.communities, hrb] using hc
            simp only [Route.communities, Option.map_some, Option.getD_some, hpa2, this]
            split <;> (try split) <;> rfl
          · simpa [hpa1, hra] using hloop
    next => simp [throw, throwThe, MonadExceptOf.throw] at hexp
  next => simp [pure, Except.pure] at hexp

theorem transfer_ok {c c' : Configuration} {s : Bgp.Session} {r : Route} {ra : BgpAttrs}
    (hebgp : s.isEbgp = true) (himpPol : s.localEnd.af.importPolicy = none)
    (hmode : s.remoteEnd.af.capabilities.allowRemoteAsOut = .always)
    (hpol : ∃ P, c.routingPolicies.find? s.remoteEnd.af.exportPolicy = some P ∧
      isAcceptAll c P = true)
    (hrb : r.bgp = some ra) (hcomm : ra.communities = {})
    (hloop : Bgp.AsPath.containsAs (#[AsSet.single s.remoteAs] ++ ra.asPath) s.localAs = false) :
    ∃ x y, Bgp.exportRoute c s.reverse r = .ok (some x) ∧ Bgp.importRoute c' s x = .ok (some y) := by
  obtain ⟨P, hP, hacc⟩ := hpol
  have hpre : ∃ pre, Bgp.preExport s.reverse r = some pre ∧ pre.nextHop = .discard ∧
      ∃ pa, pre.bgp = some pa ∧ pa.asPath = ra.asPath := by
    simp [Bgp.preExport, hrb, hebgp, Bgp.Session.reverse, guard, Bgp.preExport.reflectedClusterList,
      hmode, hcomm, Bgp.allowAsPathOut, CommunitySet.contains]
  obtain ⟨pre, hpre, hnh, pa, hpa, hpa1⟩ := hpre
  have hproc := process_acceptAll (ctx := Bgp.policyContext c s.reverse .out r) hacc pre
  have hx : Bgp.exportRoute c s.reverse r = .ok (some (Bgp.postExport s.reverse r.nextHopIp? pre)) := by
    unfold Bgp.exportRoute
    simp only [hpre]
    have hP' : c.routingPolicies.find? s.reverse.localEnd.af.exportPolicy = some P := hP
    simp [hP', hproc, bind, Except.bind, pure, Except.pure]
  have hy : ∃ y, Bgp.importRoute c' s (Bgp.postExport s.reverse r.nextHopIp? pre) = .ok (some y) := by
    unfold Bgp.importRoute
    simp only [Bgp.postExport, hpa, Option.getD_some, hebgp, Bgp.Session.reverse, Route.nextHopIp?, hnh,
      ite_true]
    rw [hpa1, hloop]
    simp [himpPol, pure, Except.pure]
  obtain ⟨y, hy⟩ := hy
  exact ⟨_, y, hx, hy⟩

end FatTreeRF
