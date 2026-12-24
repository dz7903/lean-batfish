import LeanBatfishLib

set_option linter.unusedSimpArgs false

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem callTrue (n : Nat) (ctx : Context) (s : State) (cn : String) :
    callPolicy (n + 2) ⟨cn, #[.static .returnTrue]⟩ ctx s = .ok ({ value := true }, s) := by
  simp only [callPolicy.eq_2]
  rfl

theorem lookup_eq (ctx : Context) (s : State) (name : String) :
    lookupPolicy name ctx s = .ok (ctx.config.routingPolicies.find? name, s) := rfl

theorem evalCall (n : Nat) (ctx : Context) (s : State) (cname cn : String)
    (hc : ctx.config.routingPolicies.find? cname = some ⟨cn, #[.static .returnTrue]⟩) :
    ∃ s', eval (n + 3) (.call cname) ctx s = .ok ({ value := true }, s') ∧ s'.output = s.output ∧
      s'.suppressed = s.suppressed := by
  rw [show n + 3 = (n + 2).succ from rfl, eval.eq_3]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, lookup_eq, hc]
  refine ⟨_, ?_, rfl, rfl⟩
  simp only [get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ReaderT.read,
    StateT.get, StateT.lift, pure, Except.pure, ReaderT.pure, StateT.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, bind, ReaderT.bind, StateT.bind, Except.bind, callTrue]


theorem execIf (n : Nat) (ctx : Context) (s : State) (cname cn : String)
    (hc : ctx.config.routingPolicies.find? cname = some ⟨cn, #[.static .returnTrue]⟩) :
    ∃ s', exec (n + 4) (.ifThen (.call cname) #[.static .exitAccept] #[.static .exitReject]) ctx s
      = .ok ({ value := true, exit := true }, s') ∧ s'.output = s.output ∧
      s'.suppressed = s.suppressed := by
  obtain ⟨s', hs', ho, hsup⟩ := evalCall n ctx s cname cn hc
  refine ⟨s', ?_, ho, hsup⟩
  rw [show n + 4 = (n + 3).succ from rfl, exec.eq_3]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hs']
  rw [show n + 3 = (n + 2).succ from rfl]
  simp only [execAll.eq_2]
  rfl

theorem process_trivial (ctx : Context) (pol : RoutingPolicy) (cname cn : String) (out : Route)
    (hp : pol.statements = #[.ifThen (.call cname) #[.static .exitAccept] #[.static .exitReject]])
    (hc : ctx.config.routingPolicies.find? cname = some ⟨cn, #[.static .returnTrue]⟩) :
    Policy.process ctx pol out = .ok ⟨true, out⟩ := by
  rcases pol with ⟨pn, ps⟩
  simp only at hp
  subst hp
  unfold Policy.process
  obtain ⟨s', hs', ho, hsup⟩ := execIf 251 ctx { output := out } cname cn hc
  rw [show policyFuel = (251 + 4) + 1 from rfl]
  simp only [callPolicy.eq_2]
  simp only at ho hsup
  simp [hs', ho, hsup, bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run, pure,
    Except.pure, ReaderT.pure, StateT.pure]

/-! ## One hop of a route over an eBGP session without policies -/

/-- What pre-export makes of `r` (with attributes `a`) over an eBGP session. -/
def preOut (s : Bgp.Session) (r : Route) (a : BgpAttrs) : Route :=
  { r with
    nextHop := .discard, protocol := .bgp, nonRouting := false, nonForwarding := false
    admin := Bgp.adminCost s.remoteEnd.process .bgp, tag := unsetRouteTag
    metric := if !(a.receivedFrom == .self) then 0 else r.metric
    bgp := some { a with srcProtocol := some r.protocol, originatorIp := s.localEnd.process.routerId
                         clusterList := #[] } }

theorem preExport_eq {s : Bgp.Session} {r : Route} {a : BgpAttrs} (hE : s.isEbgp = true)
    (hb : r.bgp = some a) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hc : a.communities = {}) : Bgp.preExport s r = some (preOut s r a) := by
  simp [Bgp.preExport, hb, hE, hm, hc, Bgp.allowAsPathOut, CommunitySet.contains, preOut,
    Bgp.preExport.reflectedClusterList, guard, pure, bind, Option.bind]


theorem preExport_inv {s : Bgp.Session} {r pre : Route} (hE : s.isEbgp = true)
    (h : Bgp.preExport s r = some pre) : ∃ a, r.bgp = some a ∧ pre = preOut s r a := by
  cases hb : r.bgp with
  | none => simp [Bgp.preExport, hb, bind, Option.bind] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simp only [Bgp.preExport, hb, hE, bind, Option.bind, guard, pure] at h
    simp only [Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_and, Bool.or_false,
      Bool.and_true, Bool.true_or] at h
    repeat' split at h
    all_goals first | cases h | skip
    all_goals simp_all [preOut, Bgp.preExport.reflectedClusterList, pure]


/-- An export policy that accepts every route unchanged, as Batfish generates for a neighbor
without route map: it calls a common policy that returns true. -/
def TrivialExport (c : Configuration) (s : Bgp.Session) : Prop :=
  ∃ (pol : RoutingPolicy) (cname cn : String), c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
    pol.statements = #[.ifThen (.call cname) #[.static .exitAccept] #[.static .exitReject]] ∧
    c.routingPolicies.find? cname = some ⟨cn, #[.static .returnTrue]⟩

theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} {r pre : Route}
    (ht : TrivialExport c s) (hpre : Bgp.preExport s r = some pre) :
    Bgp.exportRoute c s r = .ok (some (Bgp.postExport s r.nextHopIp? pre)) := by
  obtain ⟨pol, cname, cn, hpol, hst, hcn⟩ := ht
  have hp := process_trivial (Bgp.policyContext c s .out r) pol cname cn pre hst hcn
  simp [Bgp.exportRoute, hpre, hpol, hp, bind, Except.bind, pure, Except.pure]

theorem exportRoute_inv {c : Configuration} {s : Bgp.Session} {r x : Route}
    (ht : TrivialExport c s) (h : Bgp.exportRoute c s r = .ok (some x)) :
    ∃ pre, Bgp.preExport s r = some pre ∧ x = Bgp.postExport s r.nextHopIp? pre := by
  cases hpre : Bgp.preExport s r with
  | none => simp [Bgp.exportRoute, hpre, pure, Except.pure] at h
  | some pre =>
    rw [exportRoute_eq ht hpre] at h
    simp only [Except.ok.injEq, Option.some.injEq] at h
    exact ⟨pre, rfl, h.symm⟩

/-- What import makes of `x` (with attributes `a` and next hop `ip`) over an eBGP session
without import policy. -/
def impOut (s : Bgp.Session) (x : Route) (ip : Ip) (a : BgpAttrs) : Route :=
  { x with
    admin := Bgp.adminCost s.localEnd.process .bgp, nextHop := .ip ip, protocol := .bgp
    bgp := some { a with receivedFrom := .ip s.remoteIp, srcProtocol := some .bgp,
                         originMechanism := .learned, receivedFromRouteReflectorClient := false } }

theorem importRoute_eq {c : Configuration} {s : Bgp.Session} {x : Route} {a : BgpAttrs} {ip : Ip}
    (hE : s.isEbgp = true) (hi : s.localEnd.af.importPolicy = none) (hb : x.bgp = some a)
    (hn : Bgp.AsPath.containsAs a.asPath s.localAs = false) (hip : x.nextHopIp? = some ip) :
    Bgp.importRoute c s x = .ok (some (impOut s x ip a)) := by
  simp [Bgp.importRoute, hb, hn, hip, hE, hi, impOut, pure, Except.pure, bind, Except.bind]

theorem importRoute_inv {c : Configuration} {s : Bgp.Session} {x y : Route}
    (hE : s.isEbgp = true) (hi : s.localEnd.af.importPolicy = none)
    (h : Bgp.importRoute c s x = .ok (some y)) :
    ∃ a ip, x.bgp = some a ∧ Bgp.AsPath.containsAs a.asPath s.localAs = false ∧
      x.nextHopIp? = some ip ∧ y = impOut s x ip a := by
  cases hb : x.bgp with
  | none => simp [Bgp.importRoute, hb, pure, Except.pure] at h
  | some a =>
    cases hn : Bgp.AsPath.containsAs a.asPath s.localAs with
    | true => simp [Bgp.importRoute, hb, hn, pure, Except.pure, bind, Except.bind] at h
    | false =>
      cases hip : x.nextHopIp? with
      | none => simp [Bgp.importRoute, hb, hn, hip, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | some ip =>
        rw [importRoute_eq hE hi hb hn hip] at h
        simp only [Except.ok.injEq, Option.some.injEq] at h
        exact ⟨a, ip, rfl, hn, rfl, h.symm⟩


/-! ## What a router sends -/

open Reasoning in
/-- Every route a router sends over a session without add-path, when it exports from its BGP
RIB and generates no route for the neighbor, is the export of one of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hrib : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ ys) :
    ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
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
        obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
        simp only [hrib, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
        subst hpairs
        simp only [Array.append_empty] at hq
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
            refine ⟨x, hx, ?_⟩
            rw [hyr, hq'.2]; exact ho
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · obtain ⟨g, hg, _⟩ := mem_collect hgens hy
      rw [hgen] at hg; simp at hg

open Reasoning in
/-- A router sends, over a session without add-path, the export of each best path that it
keeps for sending: one active in its main RIB, or one it originated when it exports from its
BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · rcases hkeep with hact | ⟨hrib, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hrib, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


/-! ## A whole hop -/

/-- What a route learned over one hop looks like. -/
structure Hop (s s' : Bgp.Session) (r : Route) (a : BgpAttrs) (y : Route) : Prop where
  network : y.network = r.network
  generated : y.generated = r.generated
  nonRouting : y.nonRouting = false
  protocol : y.protocol = .bgp
  metric : y.metric = if !(a.receivedFrom == .self) then 0 else r.metric
  admin : y.admin = Bgp.adminCost s'.localEnd.process .bgp
  nextHop : y.nextHop = .ip s.localIp
  bgp : y.bgp = some { a with
    asPath := #[AsSet.single s.localAs] ++ a.asPath, weight := 0, communities := {},
    localPreference := 100, pathId := none, srcProtocol := some .bgp,
    originatorIp := s.localEnd.process.routerId, clusterList := #[],
    receivedFrom := .ip s'.remoteIp, originMechanism := .learned,
    receivedFromRouteReflectorClient := false }

theorem hop_of {s s' : Bgp.Session} {r : Route} {a b : BgpAttrs} {ip : Ip} {x y : Route}
    (hE : s.isEbgp = true) (hsc : s.localEnd.af.capabilities.sendCommunity = false)
    (hse : s.localEnd.af.capabilities.sendExtendedCommunity = false)
    (hx : x = Bgp.postExport s r.nextHopIp? (preOut s r a)) (hb : x.bgp = some b)
    (hip : x.nextHopIp? = some ip) (hy : y = impOut s' x ip b) : Hop s s' r a y := by
  subst hx hy
  simp only [Bgp.postExport, preOut, Route.nextHopIp?, hE, hsc, hse] at hb hip ⊢
  simp only [Option.some.injEq, ite_true] at hb hip
  subst hb hip
  constructor <;> simp [impOut, BgpAttrs.defaultLocalPreference, Bgp.dropNonTransitive,
    CommunitySet.filter, Bgp.aggregatePreference]

end FatTree.Trial
