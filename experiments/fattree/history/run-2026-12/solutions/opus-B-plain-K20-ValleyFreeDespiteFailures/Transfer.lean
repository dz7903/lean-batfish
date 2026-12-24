import experiments.fattree.runs.trial.Defs

/-!
# How a route for the destination moves over one session

The export policies accept every route unchanged (`trivialExport`), and there is no import
policy, so the route a neighbor receives is the sender's route with the sender's AS prepended,
and a few attributes reset.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

theorem callPolicy_triv (f : Nat) (ctx : Context) (common : String) (q P : RoutingPolicy)
    (hq : ctx.config.routingPolicies.find? common = some q)
    (hqs : q.statements = #[.static .returnTrue])
    (hP : P.statements = #[.ifThen (.call common) #[.static .exitAccept] #[.static .exitReject]])
    (s : State) : ((callPolicy (f+5) P).run ctx).run s = .ok ({exit := true, value := true}, s) := by
  rw [callPolicy, hP]
  simp [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, exec.eq_3, eval.eq_3, lookupPolicy,
    callPolicy.eq_2, hqs, exec.eq_2, execAll.eq_2, staticStatement, ReaderT.run, StateT.run, bind,
    ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, read,
    readThe, MonadReaderOf.read, ReaderT.read, hq, MonadState.get, MonadReader.read, liftM, monadLift,
    MonadLift.monadLift, StateT.lift]

theorem process_triv {c : Configuration} {name : String} (h : trivialExport c name = true) :
    ∃ P, c.routingPolicies.find? name = some P ∧
      ∀ (ctx : Context), ctx.config = c → ∀ out, Policy.process ctx P out = .ok ⟨true, out⟩ := by
  unfold trivialExport at h
  split at h
  · cases h
  rename_i P hP
  refine ⟨P, hP, ?_⟩
  intro ctx hctx out
  split at h
  · rename_i common ts fs hst
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, _⟩, h1⟩, h2⟩ := h
    split at h1
    · rename_i hts hfs
      split at h2
      · rename_i q hq
        split at h2
        · rename_i hqs
          have hP' : P.statements = #[.ifThen (.call common) #[.static .exitAccept]
              #[.static .exitReject]] := by
            rcases P with ⟨_, ⟨l⟩⟩
            rcases ts with ⟨lt⟩; rcases fs with ⟨lf⟩
            simp only [] at hst hts hfs
            subst hst hts hfs; rfl
          have hqs' : q.statements = #[.static .returnTrue] := by
            rcases q with ⟨_, ⟨l⟩⟩
            simp only [] at hqs; subst hqs; rfl
          have := callPolicy_triv 251 ctx common q P (hctx ▸ hq) hqs' hP' { output := out }
          simp only [Policy.process, policyFuel]
          rw [show (256 : Nat) = 251 + 5 from rfl, this]
          rfl
        · cases h2
      · cases h2
    · cases h1
  · cases h

/-- The facts about a session that make a route move unchanged. -/
structure SessionOk (ck cv : Configuration) (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  always : s.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  noComm : s.reverse.localEnd.af.capabilities.sendCommunity = false
  noExt : s.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  noImport : s.localEnd.af.importPolicy = none
  triv : trivialExport ck s.reverse.localEnd.af.exportPolicy = true

theorem rev_localAs (s : Bgp.Session) : s.reverse.localAs = s.remoteAs := rfl
theorem rev_localIp (s : Bgp.Session) : s.reverse.localIp = s.remoteIp := rfl

theorem empty_filter (p : Community → Bool) : ({} : CommunitySet).filter p = {} := rfl

/-- What a route becomes over a session. -/
theorem transfer {ck cv : Configuration} {s : Bgp.Session} (hs : SessionOk ck cv s) {r : Route}
    {a : BgpAttrs} (hr : r.bgp = some a) (hc : a.communities = {}) {x : Route}
    (hx : Bgp.exportRoute ck s.reverse r = .ok (some x)) {y : Route}
    (hy : Bgp.importRoute cv s x = .ok (some y)) :
    y.network = r.network ∧ y.protocol = .bgp ∧ y.generated = r.generated ∧
      y.nextHop = .ip s.remoteIp ∧ ∃ b, y.bgp = some b ∧
        b.asPath = #[AsSet.single s.remoteAs] ++ a.asPath ∧ b.communities = {} ∧ b.weight = 0 ∧
        b.localPreference = 100 ∧ b.originMechanism = .learned ∧
        b.receivedFrom = .ip s.remoteIp ∧ b.pathId = none := by
  obtain ⟨P, hP, hproc⟩ := process_triv hs.triv
  have hrev : s.reverse.isEbgp = true := hs.ebgp
  unfold Bgp.exportRoute at hx
  simp only [Bgp.preExport, hr, hrev, hs.always, hc, Bgp.allowAsPathOut] at hx
  simp [Option.bind, guard, failure, Bgp.preExport.reflectedClusterList, hrev, pure, bind,
    Except.bind, Except.pure, hP, hproc (Bgp.policyContext ck s.reverse .out r) rfl, CommunitySet.contains, Bgp.noAdvertise, hc] at hx
  subst hx
  unfold Bgp.importRoute at hy
  simp [Bgp.postExport, hs.noComm, hs.noExt, hrev, hs.noImport, Route.nextHopIp?, pure,
    Except.pure, bind, Except.bind, Bgp.dropNonTransitive, empty_filter, rev_localAs, rev_localIp] at hy
  split at hy
  · cases hy
  · simp only [Except.ok.injEq, Option.some.injEq] at hy
    subst hy
    simp [hs.ebgp, BgpAttrs.defaultLocalPreference]

end FatTreeVF

namespace FatTreeVF
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

/-- A route whose AS path does not have the receiver's AS gets over the session. -/
theorem transfer_ex {ck cv : Configuration} {s : Bgp.Session} (hs : SessionOk ck cv s) {r : Route}
    {a : BgpAttrs} (hr : r.bgp = some a) (hc : a.communities = {})
    (hno : Bgp.AsPath.containsAs (#[AsSet.single s.remoteAs] ++ a.asPath) s.localAs = false) :
    ∃ x, Bgp.exportRoute ck s.reverse r = .ok (some x) ∧
      ∃ y, Bgp.importRoute cv s x = .ok (some y) := by
  obtain ⟨P, hP, hproc⟩ := process_triv hs.triv
  have hrev : s.reverse.isEbgp = true := hs.ebgp
  unfold Bgp.exportRoute
  simp only [Bgp.preExport, hr, hrev, hs.always, hc, Bgp.allowAsPathOut]
  simp [Option.bind, guard, Bgp.preExport.reflectedClusterList, hrev, pure, bind,
    Except.bind, Except.pure, hP, hproc (Bgp.policyContext ck s.reverse .out r) rfl,
    CommunitySet.contains, Bgp.noAdvertise, hc]
  unfold Bgp.importRoute
  simp [Bgp.postExport, hs.noComm, hs.noExt, hrev, hs.noImport, Route.nextHopIp?, pure,
    Except.pure, bind, Except.bind, Bgp.dropNonTransitive, empty_filter, rev_localAs, rev_localIp, hno]

end FatTreeVF
