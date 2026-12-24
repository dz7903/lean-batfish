import experiments.fattree.runs.trial.Defs

/-!
# What a router sends and receives under the policy `plain`

Every session's export policy accepts every route unchanged (`process_export`), so a router
sends, over a session, the post-export of the pre-export of each of its best paths
(`exports_iff`); the receiver takes it as is when it has no import policy (`importRoute_eq`).
-/

namespace FatTree.PlainReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- The export policy Batfish generates accepts every route unchanged. -/
theorem process_export {ctx : Context} {P Q : RoutingPolicy} {cn : String}
    (hP : P.statements = exportStmts cn) (hQ : ctx.config.routingPolicies.find? cn = some Q)
    (hQs : Q.statements = #[.static .returnTrue]) (out : Route) :
    Policy.process ctx P out = .ok { accepted := true, output := out } := by
  obtain ⟨pn, ps⟩ := P
  obtain ⟨qn, qs⟩ := Q
  simp only at hP hQs
  subst hP hQs
  unfold Policy.process
  rw [show policyFuel = 252 + 1 + 1 + 1 + 1 from rfl, callPolicy.eq_2]
  simp only [exportStmts, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
  rw [exec.eq_def]
  simp only
  rw [eval.eq_def]
  simp only [lookupPolicy, callPolicy.eq_2, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
    exec.eq_2, execAll.eq_2]
  rw [show (252:Nat) = 251 + 1 from rfl]
  simp [exec.eq_2, hQ, staticStatement, MonadStateOf.modifyGet, ReaderT.run, StateT.run, bind,
    ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, read,
    get, modify, modifyGet, MonadState.modifyGet, ReaderT.read, getThe, MonadStateOf.get,
    StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.modifyGet, MonadReader.read,
    MonadReaderOf.read, readThe]

theorem exportShape {c : Configuration} {s : Bgp.Session} (h : exportShapeB c s = true) :
    ∃ P cn Q, c.routingPolicies.find? s.localEnd.af.exportPolicy = some P ∧
      P.statements = exportStmts cn ∧ c.routingPolicies.find? cn = some Q ∧
      Q.statements = #[.static .returnTrue] := by
  unfold exportShapeB at h
  split at h
  · rename_i P hP
    split at h
    · rename_i cn ts fs hst
      split at h
      · rename_i hts hfs
        split at h
        · rename_i Q hQ
          split at h
          · rename_i hqs
            refine ⟨P, cn, Q, hP, ?_, hQ, ?_⟩
            · apply Array.toList_inj.mp; simp [hst, exportStmts]
              exact ⟨Array.toList_inj.mp (by simp [hts]), Array.toList_inj.mp (by simp [hfs])⟩
            · apply Array.toList_inj.mp; simp [hqs]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Exporting a route over a session whose policy accepts everything. -/
theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} (h : exportShapeB c s = true)
    (r : Route) :
    Bgp.exportRoute c s r = .ok ((Bgp.preExport s r).map (Bgp.postExport s r.nextHopIp?)) := by
  obtain ⟨P, cn, Q, hP, hPs, hQ, hQs⟩ := exportShape h
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => rfl
  | some pre =>
    simp only [hP]
    rw [process_export (ctx := Bgp.policyContext c s .out r) hPs hQ hQs pre]
    rfl

theorem exportOk_parts {k : Router} {s : Bgp.Session} (h : exportOkB k s = true) :
    s.advertiseInactive = true ∧ s.additionalPaths = false ∧
      s.localEnd.peer.generatedRoutes = #[] ∧
      s.localEnd.af.capabilities.allowRemoteAsOut = .always ∧
      k.config.exportBgpFromBgpRib = true ∧ exportShapeB k.config s = true := by
  simp only [exportOkB, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, ?_, h5, h6⟩
  split at h4
  · assumption
  · cases h4

/-- What a router sends over a session: exactly the exports of its best paths. -/
theorem mem_exports {k : Router} {s : Bgp.Session} (hk : exportOkB k s = true)
    {p : BgpProcess} (hp : k.bgp = some p) {ks : RouterState} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {x : Route} :
    x ∈ xs ↔ ∃ r ∈ ks.bgpBest, ∃ pre, Bgp.preExport s r = some pre ∧
      x = Bgp.postExport s r.nextHopIp? pre := by
  obtain ⟨hadv, hap, hgen, _, hrib, hshape⟩ := exportOk_parts hk
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, hgens, hx⟩ := bind_ok hx
  simp only [hgen, Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hgens
  subst hgens
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  simp only [Array.foldl_empty]
  unfold Router.exportPairs at hpairs
  simp only [hp] at hpairs
  obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
  simp only [hrib, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
  subst hpairs
  simp only [hap, Bool.false_eq_true, ↓reduceIte, Array.append_empty] at hfrom hsent
  constructor
  · intro hx
    obtain ⟨⟨r, r'⟩, hrr, zs, hzs, hxz⟩ := mem_collect hsent hx
    simp only [pure, bind, Except.bind, Except.pure, Except.ok.injEq] at hzs
    subst hzs
    simp only [Array.mem_singleton] at hxz
    subst hxz
    obtain ⟨r0, hr0, ws, hws, hw⟩ := mem_collect hfrom (Array.mem_toList_iff.mp hrr)
    simp only [hadv, Bool.true_or, ↓reduceIte] at hws
    rw [exportRoute_eq hshape] at hws
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hws
    subst hws
    cases hpre : Bgp.preExport s r0 with
    | none => simp [hpre] at hw
    | some pre =>
      simp only [hpre, Option.map_some, Option.toArray_some, Array.mem_singleton,
        Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨r, Array.mem_toList_iff.mp hr0, pre, hpre, rfl⟩
  · rintro ⟨r, hr, pre, hpre, rfl⟩
    have hpr : (r, Bgp.postExport s r.nextHopIp? pre) ∈ fromRib := by
      refine collect_mem hfrom (x := r) (zs := #[(r, Bgp.postExport s r.nextHopIp? pre)])
        (Array.mem_toList_iff.mpr hr) ?_ (by simp)
      simp [hadv, exportRoute_eq hshape, hpre, bind, Except.bind, pure, Except.pure]
    exact collect_mem hsent (x := (r, Bgp.postExport s r.nextHopIp? pre))
      (zs := #[Bgp.postExport s r.nextHopIp? pre]) (Array.mem_toList_iff.mpr hpr) rfl (by simp)

end FatTree.PlainReach

namespace FatTree.PlainReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- What a route keeps through export and import. -/
structure Moved (s : Bgp.Session) (r y : Route) (attrs : BgpAttrs) : Prop where
  network : y.network = r.network
  generated : y.generated = r.generated
  protocol : y.protocol = .bgp
  nextHop : y.nextHop = .ip s.remoteIp
  bgpAttrs : ∃ a, y.bgp = some a ∧ a.asPath = #[AsSet.single s.remoteAs] ++ attrs.asPath ∧
    a.weight = 0 ∧ a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    a.receivedFrom = .ip s.remoteIp ∧
    (attrs.communities.toArray = #[] → a.communities.toArray = #[])
  noLoop : Bgp.AsPath.containsAs (#[AsSet.single s.remoteAs] ++ attrs.asPath) s.localAs = false

theorem preExport_facts {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre)
    (he : s.isEbgp = true) :
    ∃ attrs, r.bgp = some attrs ∧ pre.network = r.network ∧ pre.generated = r.generated ∧
      pre.nextHop = .discard ∧ pre.protocol = .bgp ∧
      ∃ a, pre.bgp = some a ∧ a.asPath = attrs.asPath ∧ a.communities = attrs.communities := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨attrs, hattrs, _, _, _, _, _, _, _, _, _, _, cl, _, rfl⟩ := h
  exact ⟨attrs, hattrs, rfl, rfl, rfl, by simp [he], _, rfl, rfl, rfl⟩

theorem preExport_exists {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hr : r.bgp = some attrs)
    (he : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hc : attrs.communities.toArray = #[]) : ∃ pre, Bgp.preExport s r = some pre := by
  have hna : attrs.communities.contains Bgp.noAdvertise = false := by
    simp [CommunitySet.contains, hc]
  have hne : attrs.communities.contains Bgp.noExport = false := by
    simp [CommunitySet.contains, hc]
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hr, he, hm, hna, hne, Bgp.allowAsPathOut, guard, Option.bind]

theorem postExport_facts {s : Bgp.Session} {pre : Route} (he : s.isEbgp = true)
    (hnh : pre.nextHop = .discard) (hp : pre.protocol = .bgp) {a : BgpAttrs}
    (ha : pre.bgp = some a) (nh : Option Ip) :
    let e := Bgp.postExport s nh pre
    e.network = pre.network ∧ e.generated = pre.generated ∧ e.protocol = .bgp ∧
      e.nextHop = .ip s.localIp ∧
      ∃ b, e.bgp = some b ∧ b.asPath = #[AsSet.single s.localAs] ++ a.asPath ∧ b.weight = 0 ∧
        b.localPreference = 100 ∧ b.originMechanism = a.originMechanism ∧
        (a.communities.toArray = #[] → b.communities.toArray = #[]) := by
  obtain ⟨ap, ⟨cs⟩⟩ := a
  simp only [Bgp.postExport, ha, Option.getD_some, he, ↓reduceIte, Route.nextHopIp?, hnh, hp]
  refine ⟨?_, ?_, ?_, ?_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try trivial)
  all_goals (try rfl)
  intro hc
  simp only [Bgp.dropNonTransitive, CommunitySet.filter]
  subst hc
  split <;> (try split) <;> rfl

theorem importRoute_facts {c : Configuration} {s : Bgp.Session} {e y : Route}
    (hpol : s.localEnd.af.importPolicy = none) (he : s.isEbgp = true)
    (h : Bgp.importRoute c s e = .ok (some y)) :
    ∃ b nh, e.bgp = some b ∧ Bgp.AsPath.containsAs b.asPath s.localAs = false ∧
      e.nextHopIp? = some nh ∧ y.network = e.network ∧ y.generated = e.generated ∧
      y.protocol = .bgp ∧ y.nextHop = .ip nh ∧
      ∃ a, y.bgp = some a ∧ a.asPath = b.asPath ∧ a.weight = b.weight ∧
        a.localPreference = b.localPreference ∧ a.originMechanism = .learned ∧
        a.receivedFrom = .ip s.remoteIp ∧ a.communities = b.communities := by
  unfold Bgp.importRoute at h
  cases hb : e.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some b =>
    by_cases hc : Bgp.AsPath.containsAs b.asPath s.localAs = true
    · simp [hb, hc, pure, Except.pure] at h
    · cases hnh : e.nextHopIp? with
      | none => simp [hb, hc, hnh, throw, throwThe, MonadExceptOf.throw] at h
      | some nh =>
        simp only [hb, hc, hnh, hpol, Option.bind_none, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at h
        subst h
        refine ⟨b, nh, rfl, by simpa using hc, rfl, rfl, rfl, by simp [he], rfl, _, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl⟩

theorem importRoute_exists {c : Configuration} {s : Bgp.Session} {e : Route} {b : BgpAttrs}
    {nh : Ip} (hpol : s.localEnd.af.importPolicy = none) (hb : e.bgp = some b)
    (hc : Bgp.AsPath.containsAs b.asPath s.localAs = false) (hnh : e.nextHopIp? = some nh) :
    ∃ y, Bgp.importRoute c s e = .ok (some y) := by
  unfold Bgp.importRoute
  simp [hb, hc, hnh, hpol, pure, Except.pure]

end FatTree.PlainReach
