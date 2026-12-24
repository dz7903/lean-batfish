import LeanBatfishLib

/-!
# How a route crosses an eBGP session of the fat tree

The sessions of the fat tree under `plain` are eBGP sessions without route maps: Batfish's
export policy accepts every route unchanged (`isPeerExport`, `process_peerExport`), no
communities are sent, and there is no import policy. So a route that crosses a session gets
the sender's AS prepended, weight 0, the default local preference, no communities and the
sender's address as next hop (`exportRoute_eq`), and the receiver takes it unless its AS is
in the path (`importRoute_eq`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-! ## The export policy -/

def isReturnTrue : Option RoutingPolicy → Bool
  | some p => match p.statements.toList with
    | [.static .returnTrue] => true
    | _ => false
  | none => false

/-- The peer export policy Batfish writes for a Cisco neighbor without route map: accept if
the common export policy, which returns true, does. -/
def isPeerExport (c : Configuration) (pol : RoutingPolicy) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.call n) ts fs] =>
    match ts.toList, fs.toList with
    | [.static .exitAccept], [.static .exitReject] => isReturnTrue (c.routingPolicies.find? n)
    | _, _ => false
  | _ => false

theorem callPolicy_peerExport (ctx : Context) (n name pn : String) (out : Route)
    (hp : ctx.config.routingPolicies.find? n = some ⟨pn, #[.static .returnTrue]⟩) (f : Nat) :
    ∃ s : State, (((callPolicy (f+6) ⟨name, #[.ifThen (.call n) #[.static .exitAccept]
      #[.static .exitReject]]⟩).run ctx).run {output := out}) =
      .ok (({exit := true, value := true} : Result), s) ∧ s.output = out ∧ s.suppressed = none := by
  simp [hp, callPolicy, exec, eval, execAll, lookupPolicy, staticStatement, ← Array.forIn_toList,
    List.forIn_cons, List.forIn_nil, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    read, ReaderT.read, MonadReaderOf.read, readThe, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, set,
    StateT.set, MonadStateOf.set]

/-- The peer export policy accepts every route, unchanged. -/
theorem process_peerExport {ctx : Context} {pol : RoutingPolicy}
    (h : isPeerExport ctx.config pol = true) (out : Route) :
    Policy.process ctx pol out = .ok ⟨true, out⟩ := by
  obtain ⟨name, stmts⟩ := pol
  unfold isPeerExport at h
  simp only at h
  split at h
  next n ts fs hst =>
    split at h
    next hts hfs =>
      unfold isReturnTrue at h
      split at h
      next p hp =>
        split at h
        next hps =>
          obtain ⟨pn, pst⟩ := p
          simp only at hps hst
          have e1 : stmts = #[.ifThen (.call n) ts fs] := by cases stmts; simp_all
          have e2 : ts = #[.static .exitAccept] := by cases ts; simp_all
          have e3 : fs = #[.static .exitReject] := by cases fs; simp_all
          have e4 : pst = #[.static .returnTrue] := by cases pst; simp_all
          subst e1 e2 e3 e4
          obtain ⟨s, hs, hout, hsup⟩ := callPolicy_peerExport ctx n name pn out hp 250
          unfold Policy.process
          rw [show policyFuel = 250 + 6 from rfl]
          simp only [hs, bind, Except.bind, pure, Except.pure, hout, hsup]
          rfl
        all_goals simp_all
      all_goals simp_all
    all_goals simp_all
  all_goals simp_all

/-! ## Export -/

/-- What a session of the fat tree needs, seen from the sender. -/
structure PlainSession (c : Configuration) (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  always : s.localEnd.af.capabilities.allowRemoteAsOut = .always
  noComm : s.localEnd.af.capabilities.sendCommunity = false
  noExt : s.localEnd.af.capabilities.sendExtendedCommunity = false
  policy : ∃ pol, c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
    isPeerExport c pol = true

/-- The route sent for `r`, with BGP attributes `a`. -/
def sentRoute (s : Bgp.Session) (r : Route) (a : BgpAttrs) : Route :=
  { r with
    nextHop := .ip s.localIp, protocol := .bgp, nonRouting := false, nonForwarding := false
    admin := Bgp.adminCost s.remoteEnd.process .bgp, tag := unsetRouteTag
    metric := (if a.receivedFrom == .self then r.metric else 0)
    bgp := some { a with
      srcProtocol := some r.protocol, originatorIp := s.localEnd.process.routerId
      clusterList := #[], asPath := #[AsSet.single s.localAs] ++ a.asPath, weight := 0
      communities := {}, localPreference := BgpAttrs.defaultLocalPreference, pathId := none } }

theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} (hs : PlainSession c s) {r : Route}
    {a : BgpAttrs} (ha : r.bgp = some a) (hcomm : a.communities = {}) (hp : r.protocol ≠ .aggregate) :
    Bgp.exportRoute c s r = .ok (some (sentRoute s r a)) := by
  obtain ⟨hE, hmode, hsc, hsec, pol, hpol, hpe⟩ := hs
  have hpre : Bgp.preExport s r = some { r with
      nextHop := .discard, protocol := .bgp, nonRouting := false, nonForwarding := false
      admin := Bgp.adminCost s.remoteEnd.process .bgp, tag := unsetRouteTag
      metric := (if a.receivedFrom == .self then r.metric else 0)
      bgp := some { a with
        srcProtocol := some r.protocol
        originatorIp := s.localEnd.process.routerId
        clusterList := #[] } } := by
    simp [Bgp.preExport, ha, hcomm, hE, hmode, Bgp.allowAsPathOut, CommunitySet.contains,
      Bgp.preExport.reflectedClusterList, bind, Option.bind, pure, guard, failure]
  have hproc := process_peerExport (ctx := Bgp.policyContext c s .out r) (pol := pol) hpe
  unfold Bgp.exportRoute
  rw [hpre]
  simp only [hpol, bind, Except.bind, hproc, pure, Except.pure]
  simp [Bgp.postExport, sentRoute, hE, hsc, hsec, Route.nextHopIp?, hp, Bgp.dropNonTransitive,
    CommunitySet.filter]

/-! ## Import -/

/-- The route `r`, received over session `s` (seen from the receiver), with BGP attributes `a`
and next hop `ip`. -/
def recvRoute (s : Bgp.Session) (r : Route) (a : BgpAttrs) (ip : Ip) : Route :=
  { r with
    admin := Bgp.adminCost s.localEnd.process .bgp, nextHop := .ip ip, protocol := .bgp
    bgp := some { a with
      receivedFrom := .ip s.remoteIp, srcProtocol := some .bgp, originMechanism := .learned
      receivedFromRouteReflectorClient := false } }

theorem importRoute_eq {c : Configuration} {s : Bgp.Session} (hE : s.isEbgp = true)
    (hpol : s.localEnd.af.importPolicy = none) {r : Route} {a : BgpAttrs} (ha : r.bgp = some a)
    {ip : Ip} (hip : r.nextHop = .ip ip) :
    Bgp.importRoute c s r = .ok (if Bgp.AsPath.containsAs a.asPath s.localAs then none
      else some (recvRoute s r a ip)) := by
  unfold Bgp.importRoute
  simp only [ha, hpol, Option.bind_none]
  split
  · simp [pure, Except.pure, *]
  · simp [Route.nextHopIp?, hip, bind, Except.bind, pure, Except.pure, recvRoute, hE, *]

/-! ## What a router sends -/

/-- Over a session without add-path and generated routes, from a router that exports from its
BGP RIB, a router sends exports of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hrib : k.config.exportBgpFromBgpRib = true)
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
    rw [hgen] at hgens
    simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hgens
    subst hgens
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
        obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
        simp only [hrib, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Array.append_empty] at hpairs
        subst hpairs
        obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hfrom hq
        split at hws
        · obtain ⟨o, ho, hws⟩ := bind_ok hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r'' =>
            have hq' : r = x ∧ r' = r'' := by simpa using hq
            have hx := Array.mem_toList_iff.mp hx
            rw [hadd] at hx
            exact ⟨x, hx, by rw [hyr, hq'.2]; exact ho⟩
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · simp at hy

/-- A router sends, over a session without add-path, the export of each best path that it may
send: one active in its main RIB, or one it originated when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · have hk : (s.advertiseInactive || (k.config.exportBgpFromBgpRib &&
          (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        simp only [Bool.or_eq_true] at hkeep ⊢
        rcases hkeep with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      simp only [hk, ↓reduceIte, he, bind, Except.bind, pure, Except.pure, Option.map_some,
        Option.toArray_some]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## Locally originated routes -/

theorem localBest_mem (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  -- Each step keeps a route of every network the array had, and adds one of the new route's.
  have step : ∀ (acc : Array Route) (a : Route),
      let acc' := (let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc)
      (∃ y ∈ acc', y.network = a.network) ∧
        ∀ z ∈ acc, ∃ y ∈ acc', y.network = z.network := by
    intro acc a
    simp only []
    split
    · exact ⟨⟨a, Array.mem_push_self, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
    · rename_i i hi
      obtain ⟨hlt, hfi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hfi
      have hget : acc[i]! = acc[i] := by simp [hlt]
      split
      · refine ⟨⟨a, ?_, rfl⟩, fun z hz => ?_⟩
        · show a ∈ acc.setIfInBounds i a
          exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
        · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
          by_cases hij : i = j
          · subst hij
            refine ⟨a, ?_, hfi.1.symm⟩
            show a ∈ acc.setIfInBounds i a
            exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
          · refine ⟨acc[j], ?_, rfl⟩
            show acc[j] ∈ acc.setIfInBounds i a
            exact Array.mem_iff_getElem.mpr ⟨j, by simp [hj], Array.getElem_setIfInBounds_ne hj hij⟩
      · exact ⟨⟨acc[i], Array.getElem_mem hlt, hfi.1⟩, fun z hz => ⟨z, hz, rfl⟩⟩
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨h1, h2⟩ := step acc a
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr h1
      · exact Or.inl h
    · right
      obtain ⟨y', hy', hn⟩ := h2 y hy
      exact ⟨y', hy', hn.trans hyx⟩

end FatTree.Plain.K20.Sol
