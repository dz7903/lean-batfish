import LeanBatfishLib

/-!
# Moving a route over one eBGP session without policies

The sessions of the fat tree under `plain` are eBGP, with Batfish's generated export policy
(which accepts everything) and no import policy. Over such a session a BGP route without the
communities `NO_ADVERTISE` and `NO_EXPORT` is always exported, with the sender's AS prepended,
and imported unless its AS path has the receiver's AS.
-/

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- Batfish's generated peer export policy: `if (call n) then exitAccept else exitReject`. -/
def peerExportCall? (p : RoutingPolicy) : Option String :=
  match p.statements.toList with
  | [.ifThen (.call n) ts fs] =>
    match ts.toList, fs.toList with
    | [.static .exitAccept], [.static .exitReject] => some n
    | _, _ => none
  | _ => none

theorem peerExportCall?_some {p : RoutingPolicy} {n : String} (h : peerExportCall? p = some n) :
    p.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]] := by
  unfold peerExportCall? at h
  split at h
  · rename_i n' ts fs hst
    split at h
    · rename_i hts hfs
      cases h
      have h1 := congrArg List.toArray hst
      have h2 := congrArg List.toArray hts
      have h3 := congrArg List.toArray hfs
      simp only [Array.toArray_toList] at h1 h2 h3
      rw [h1, h2, h3]
    · cases h
  · cases h

/-- A policy that only returns true. -/
def returnsTrue (p : RoutingPolicy) : Bool :=
  match p.statements.toList with
  | [.static .returnTrue] => true
  | _ => false

theorem returnsTrue_eq {p : RoutingPolicy} (h : returnsTrue p = true) :
    p.statements = #[.static .returnTrue] := by
  unfold returnsTrue at h
  split at h
  · rename_i hst
    have h1 := congrArg List.toArray hst
    simpa using h1
  · cases h

theorem process_peerExport (ctx : Policy.Context) (pol : RoutingPolicy) (n : String) (q : RoutingPolicy)
    (hpol : pol.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]])
    (hq : ctx.config.routingPolicies.find? n = some q) (hqs : q.statements = #[.static .returnTrue])
    (out : Route) : Policy.process ctx pol out = .ok ⟨true, out⟩ := by
  unfold Policy.process
  rw [show policyFuel = 250 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  rw [callPolicy.eq_2, hpol]
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  rw [exec.eq_def]; dsimp only
  rw [eval.eq_def]; dsimp only
  simp only [show (253 : Nat) = 252 + 1 from rfl, callPolicy.eq_2,
    show (254 : Nat) = 253 + 1 from rfl, execAll.eq_2]
  simp only [lookupPolicy, bind, StateT.bind, ReaderT.bind, pure, StateT.pure, ReaderT.pure,
    Except.bind, Except.pure, get, getThe, MonadStateOf.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, read, ReaderT.read, readThe, MonadReaderOf.read,
    StateT.run, ReaderT.run, MonadReader.read, monadLift, MonadLift.monadLift, hq]
  simp only [hqs, List.forIn_toArray, List.forIn_cons, List.forIn_nil, exec.eq_2,
    show (252 : Nat) = 251 + 1 from rfl, staticStatement, liftM, monadLift, MonadLift.monadLift,
    StateT.get, bind, ReaderT.bind, ReaderT.pure, pure, StateT.pure, StateT.bind, Except.bind,
    Except.pure]
  simp [ReaderT.pure, StateT.pure, pure, Except.pure, ReaderT.bind, StateT.bind, Except.bind, bind,
    List.forIn_toArray, List.forIn_cons, exec.eq_2, show (253 : Nat) = 252 + 1 from rfl,
    staticStatement]

/-- What a session (seen from the receiver) must satisfy: eBGP, the sender's side has the
generated export policy and sends no communities, the receiver has no import policy. -/
def sessionOkB (c : Configuration) (s : Bgp.Session) : Bool :=
  s.isEbgp &&
  (s.remoteEnd.af.capabilities.allowRemoteAsOut matches .always) &&
  !s.remoteEnd.af.capabilities.sendCommunity && !s.remoteEnd.af.capabilities.sendExtendedCommunity &&
  s.localEnd.af.importPolicy.isNone &&
  (match c.routingPolicies.find? s.remoteEnd.af.exportPolicy with
    | none => false
    | some p => match peerExportCall? p with
      | none => false
      | some n => match c.routingPolicies.find? n with
        | none => false
        | some q => returnsTrue q)

/-- The AS path a route has after crossing session `s` (seen from the receiver). -/
abbrev sentPath (s : Bgp.Session) (p : AsPath) : AsPath := #[AsSet.single s.remoteAs] ++ p

def preAttrs (s : Bgp.Session) (r : Route) (a : BgpAttrs) : BgpAttrs :=
  { a with srcProtocol := some r.protocol, originatorIp := s.reverse.localEnd.process.routerId, clusterList := #[] }

/-- The route `preExport` gives. -/
def preOf (s : Bgp.Session) (r : Route) (a : BgpAttrs) : Route :=
  { r with
    nextHop := .discard, protocol := .bgp, nonRouting := false, nonForwarding := false,
    admin := Bgp.adminCost s.reverse.remoteEnd.process .bgp, tag := unsetRouteTag,
    metric := (if a.receivedFrom == .self then r.metric else 0),
    bgp := some (preAttrs s r a) }

theorem transfer {c c' : Configuration} {s : Bgp.Session} (hs : sessionOkB c s = true)
    {r : Route} {a : BgpAttrs} (hr : r.bgp = some a)
    (hna : a.communities.contains Bgp.noAdvertise = false)
    (hne : a.communities.contains Bgp.noExport = false) :
    ∃ x, Bgp.exportRoute c s.reverse r = .ok (some x) ∧
      (Bgp.AsPath.containsAs (sentPath s a.asPath) s.localAs = true →
        Bgp.importRoute c' s x = .ok none) ∧
      (Bgp.AsPath.containsAs (sentPath s a.asPath) s.localAs = false →
        ∃ y, Bgp.importRoute c' s x = .ok (some y) ∧ y.network = r.network ∧
          y.nextHop = .ip s.remoteIp ∧ y.protocol = .bgp ∧ y.generated = r.generated ∧
          y.nonRouting = false ∧
          ∃ b, y.bgp = some b ∧ b.asPath = sentPath s a.asPath ∧ b.weight = 0 ∧
            b.localPreference = 100 ∧ b.communities.toArray = #[] ∧
            b.originMechanism = .learned ∧ b.receivedFrom = .ip s.remoteIp) := by
  simp only [sessionOkB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hs
  obtain ⟨⟨⟨⟨⟨hebgp, hallow⟩, hsc⟩, hsec⟩, himp⟩, hpol⟩ := hs
  split at hpol
  · cases hpol
  rename_i P hP
  split at hpol
  · cases hpol
  rename_i n hn
  split at hpol
  · cases hpol
  rename_i Q hQ
  have hPs := peerExportCall?_some hn
  have hQs := returnsTrue_eq hpol
  have hallow' : s.remoteEnd.af.capabilities.allowRemoteAsOut = .always := by
    revert hallow; cases s.remoteEnd.af.capabilities.allowRemoteAsOut <;> simp
  -- The export.
  have hrev1 : s.reverse.localEnd = s.remoteEnd := rfl
  have hrev2 : s.reverse.isEbgp = s.isEbgp := rfl
  have hpre : Bgp.preExport s.reverse r = some (preOf s r a) := by
    unfold Bgp.preExport preOf preAttrs
    simp [hr, hrev1, hrev2, hebgp, hallow', hna, hne, Bgp.allowAsPathOut,
      Bgp.preExport.reflectedClusterList, bind, Option.bind, guard, pure, failure]
  let pre := preOf s r a
  have hproc := process_peerExport (Bgp.policyContext c s.reverse .out r) P n Q hPs hQ hQs pre
  refine ⟨Bgp.postExport s.reverse r.nextHopIp? pre, ?_, ?_, ?_⟩
  · unfold Bgp.exportRoute
    simp only [hpre, hrev1, hP, bind, Except.bind]
    rw [hproc]
    rfl
  · intro hc
    have e1 : s.reverse.localAs = s.remoteAs := rfl
    have e2 : s.reverse.localIp = s.remoteIp := rfl
    simp only [sentPath] at hc
    simp [Bgp.importRoute, Bgp.postExport, pre, preOf, preAttrs, hrev2, hebgp, hrev1, hsc, hsec, Route.nextHopIp?, pure, Except.pure, e1, e2, hc]
  · intro hc
    have e1 : s.reverse.localAs = s.remoteAs := rfl
    have e2 : s.reverse.localIp = s.remoteIp := rfl
    simp only [sentPath] at hc
    simp [Bgp.importRoute, Bgp.postExport, pre, preOf, preAttrs, hrev2, hebgp, hrev1, hsc, hsec, Route.nextHopIp?, pure, Except.pure, himp, e1, e2, hc, sentPath, Bgp.dropNonTransitive, CommunitySet.filter, BgpAttrs.defaultLocalPreference]

end FatTreeReach

namespace FatTreeReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Everything a router sends over a session without add-path and without generated routes,
when it exports from its BGP RIB, is the export of one of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hexp : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ ys) : ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupInto hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      have hq := Array.mem_toList_iff.mp hq
      unfold Router.exportPairs at hpairs
      try simp only [] at hpairs
      split at hpairs
      case h_2 => simp [pure, Except.pure] at hpairs; subst hpairs; simp at hq
      case h_1 p' _ =>
        obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
        simp only [hexp, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        simp only [Array.append_empty] at hq
        obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib hq
        split at hws
        · obtain ⟨o, ho, hws⟩ := bind_ok hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r'' =>
            have hq' : r = x ∧ r' = r'' := by simpa using hq
            have ho' : Bgp.exportRoute k.config s x = .ok (some y) := by rw [hyr, hq'.2]; exact ho
            have hx := Array.mem_toList_iff.mp hx
            rw [hadd] at hx
            exact ⟨x, hx, ho'⟩
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · obtain ⟨g, hg, _⟩ := mem_collect hgens hy
      rw [hgen] at hg
      simp at hg

end FatTreeReach
