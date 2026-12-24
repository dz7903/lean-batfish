import experiments.fattree.runs.trial.AcceptAll

/-!
# A route sent over an eBGP session with accept-all policies

What a router learns from a neighbor's route `x`, when the neighbor's export policy accepts
every route unchanged and the receiver has no import policy.
-/

namespace Trial

open LeanBatfish LeanBatfish.Policy LeanBatfish.Bgp

theorem exportRoute_acc {c : Configuration} {s : Bgp.Session}
    (hacc : acceptAllB c s.localEnd.af.exportPolicy = true) (x : Route) :
    exportRoute c s x = .ok ((preExport s x).map (postExport s x.nextHopIp?)) := by
  unfold exportRoute
  cases hpre : preExport s x with
  | none => rfl
  | some pre =>
    obtain ⟨pol, hpol, hproc⟩ := acceptAll_process hacc (policyContext c s .out x) rfl pre
    simp only [hpol, hproc, bind, Except.bind, pure, Except.pure, Option.map_some]
    rfl

/-- What a learned route looks like. -/
structure Learned (s' s : Bgp.Session) (x z : Route) : Prop where
  network : z.network = x.network
  asPath : z.asPath = #[AsSet.single s'.localAs] ++ x.asPath
  nextHop : z.nextHop = .ip s'.localIp
  protocol : z.protocol = .bgp
  generated : z.generated = x.generated
  nonRouting : z.nonRouting = false
  nonForwarding : z.nonForwarding = false
  bgpSome : z.bgp.isSome = true
  weight : (z.bgp.getD {}).weight = 0
  localPref : (z.bgp.getD {}).localPreference = 100
  mech : (z.bgp.getD {}).originMechanism = .learned
  recv : (z.bgp.getD {}).receivedFrom = .ip s.remoteIp
  comms : (x.bgp.getD {}).communities = {} → (z.bgp.getD {}).communities = {}
  notOwn : AsPath.containsAs z.asPath s.localAs = false

theorem learned_of {c c' : Configuration} {s' s : Bgp.Session}
    (hacc : acceptAllB c s'.localEnd.af.exportPolicy = true) (hebgp : s'.isEbgp = true)
    (hebgp' : s.isEbgp = true) (himp : s.localEnd.af.importPolicy = none) {x e z : Route}
    (he : exportRoute c s' x = .ok (some e)) (hz : importRoute c' s e = .ok (some z)) :
    Learned s' s x z := by
  rw [exportRoute_acc hacc] at he
  simp only [Except.ok.injEq, Option.map_eq_some_iff] at he
  obtain ⟨pre, hpre, rfl⟩ := he
  unfold preExport at hpre
  cases hb : x.bgp with
  | none => simp [hb] at hpre
  | some ax =>
    simp only [hb, bind, Option.bind, hebgp] at hpre
    unfold importRoute at hz
    simp only [himp, Option.bind_none, postExport, hebgp, hebgp', bind, Except.bind, pure,
      Except.pure] at hz
    repeat' (split at hpre)
    all_goals (try simp at hpre)
    all_goals (subst hpre; simp [Route.nextHopIp?] at hz)
    all_goals
      split at hz
      · simp at hz
      rename_i hno
      simp only [Except.ok.injEq, Option.some.injEq] at hz
      subst hz
      constructor <;> (try intro hc) <;> simp_all [Route.asPath, BgpAttrs.defaultLocalPreference, dropNonTransitive, CommunitySet.filter]

theorem learned_exists {c c' : Configuration} {s' s : Bgp.Session}
    (hacc : acceptAllB c s'.localEnd.af.exportPolicy = true) (hebgp : s'.isEbgp = true)
    (himp : s.localEnd.af.importPolicy = none)
    (hmode : s'.localEnd.af.capabilities.allowRemoteAsOut = .always) {x : Route} {ax : BgpAttrs}
    (hb : x.bgp = some ax) (hcomm : ax.communities = {})
    (hnot : AsPath.containsAs (#[AsSet.single s'.localAs] ++ x.asPath) s.localAs = false) :
    ∃ e z, exportRoute c s' x = .ok (some e) ∧ importRoute c' s e = .ok (some z) := by
  rw [exportRoute_acc hacc]
  have hpre : ∃ pre, preExport s' x = some pre := by
    unfold preExport
    simp [hb, hebgp, hmode, hcomm, allowAsPathOut, preExport.reflectedClusterList, guard,
      CommunitySet.contains]
  obtain ⟨pre, hpre⟩ := hpre
  rw [hpre]
  suffices h : ∃ z, importRoute c' s (postExport s' x.nextHopIp? pre) = .ok (some z) by
    obtain ⟨z, hz⟩ := h; exact ⟨_, z, rfl, hz⟩
  unfold importRoute
  have hpre' := hpre
  unfold preExport at hpre'
  simp [hb, hebgp, hmode, hcomm, allowAsPathOut, preExport.reflectedClusterList, guard,
      CommunitySet.contains] at hpre'
  subst hpre'
  simp [hpre, postExport, hebgp, himp, Route.asPath, hb, Route.nextHopIp?] at hnot ⊢
  simp [hnot, pure, Except.pure]

end Trial
