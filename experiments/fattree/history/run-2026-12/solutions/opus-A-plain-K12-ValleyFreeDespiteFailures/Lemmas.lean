import LeanBatfishLib
import experiments.fattree.runs.trial.AttrFrame

/-!
# Generic facts about updates, for networks without routing policies

How routes move when export policies accept everything and change nothing, when there is no
import policy, and when the BGP RIB is built from the candidates.
-/

namespace LeanBatfish.Model

open Reasoning Policy Std.Do

set_option linter.unusedSimpArgs false

/-! ## An export policy that accepts everything -/

theorem callPolicy_simple {ctx : Context} {P Q : RoutingPolicy} {n : String} (s : State) (f : Nat)
    (hP : P.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]])
    (hQ : ctx.config.routingPolicies.find? n = some Q)
    (hQs : Q.statements = #[.static .returnTrue]) :
    ∃ s', ((callPolicy (f + 5) P).run ctx).run s = .ok (⟨true, true, false, false⟩, s') ∧
      s'.output = s.output ∧ s'.suppressed = s.suppressed := by
  obtain ⟨pn, ps⟩ := P
  obtain ⟨qn, qs⟩ := Q
  simp only at hP hQs
  subst hP hQs
  simp only [callPolicy, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
  simp only [exec, eval, execAll, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, lookupPolicy]
  simp only [callPolicy, exec, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, staticStatement]
  simp [hQ, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, read, readThe, MonadReaderOf.read, ReaderT.read, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    MonadLift.monadLift, liftM, monadLift, StateT.lift, Functor.map, StateT.map, Except.map]

theorem process_simple {ctx : Context} {P Q : RoutingPolicy} {n : String} {out : Route}
    (hP : P.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]])
    (hQ : ctx.config.routingPolicies.find? n = some Q)
    (hQs : Q.statements = #[.static .returnTrue]) :
    process ctx P out = .ok ⟨true, out⟩ := by
  obtain ⟨s', h1, h2, h3⟩ := callPolicy_simple (ctx := ctx) ({ output := out } : State) 251 hP hQ hQs
  unfold process
  have hf : policyFuel = 251 + 5 := rfl
  rw [hf]
  simp only [bind, Except.bind] at h1 ⊢
  rw [h1]
  simp [pure, Except.pure, h2, h3]

/-- The shape of an export policy that accepts everything. -/
structure SimpleExport (c : Configuration) (s : Bgp.Session) : Prop where
  shape : ∃ P Q n, c.routingPolicies.find? s.localEnd.af.exportPolicy = some P ∧
    P.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]] ∧
    c.routingPolicies.find? n = some Q ∧ Q.statements = #[.static .returnTrue]

theorem exportRoute_simple {c : Configuration} {s : Bgp.Session} (h : SimpleExport c s) (r : Route) :
    Bgp.exportRoute c s r = match Bgp.preExport s r with
      | none => .ok none
      | some pre => .ok (some (Bgp.postExport s r.nextHopIp? pre)) := by
  obtain ⟨P, Q, n, hP, hPs, hQ, hQs⟩ := h.shape
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => rfl
  | some pre =>
    simp only [hP]
    rw [process_simple (ctx := Bgp.policyContext c s .out r) hPs hQ hQs]
    rfl

/-! ## What a router sends -/

/-- Every route a router sends, when it exports from its BGP RIB, sends no additional paths
and generates no routes for the neighbor, is the export of one of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hexp : k.config.exportBgpFromBgpRib = true)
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
        obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
        simp only [hexp] at hpairs
        simp [bind, Except.bind, pure, Except.pure] at hpairs
        subst hpairs
        obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib (by simpa using hq)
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
    · obtain ⟨g, hg, _, _, _⟩ := mem_collect hgens hy
      rw [hgen] at hg
      simp at hg

/-- A router sends, over a session that advertises inactive routes and sends no additional
paths, the export of each of its best paths. -/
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

/-! ## Import without a policy -/

theorem importRoute_none {c : Configuration} {s : Bgp.Session} {r y : Route}
    (hpol : s.localEnd.af.importPolicy = none) (h : Bgp.importRoute c s r = .ok (some y)) :
    ∃ attrs nhip, r.bgp = some attrs ∧ Bgp.AsPath.containsAs attrs.asPath s.localAs = false ∧
      r.nextHopIp? = some nhip ∧
      y = { r with
        admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp),
        nextHop := .ip nhip, protocol := if s.isEbgp then .bgp else .ibgp
        bgp := some { attrs with
          receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
          originMechanism := .learned
          receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } } := by
  unfold Bgp.importRoute at h
  cases hb : r.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs with
    | true => simp [hb, hc, pure, Except.pure] at h
    | false =>
      cases hnh : r.nextHopIp? with
      | none => simp [hb, hc, hnh, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        simp [hb, hc, hnh, hpol, pure, Except.pure] at h
        exact ⟨attrs, nhip, rfl, hc, rfl, h.symm⟩

theorem importRoute_eq {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} {nhip : Ip}
    (hpol : s.localEnd.af.importPolicy = none) (hb : r.bgp = some attrs)
    (hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = false) (hnh : r.nextHopIp? = some nhip) :
    Bgp.importRoute c s r = .ok (some { r with
        admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp),
        nextHop := .ip nhip, protocol := if s.isEbgp then .bgp else .ibgp
        bgp := some { attrs with
          receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
          originMechanism := .learned
          receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }) := by
  unfold Bgp.importRoute
  simp [hb, hc, hnh, hpol, pure, Except.pure]

/-! ## Redistribution -/

theorem redistribute_attr {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y))
    (hc : c.keepsAttr = true) (hp : ∀ st ∈ pol.statements, st.keepsAttr = true) :
    (∃ b, y.bgp = some b ∧ b.asPath = #[] ∧ b.communities = {} ∧ b.receivedFrom = .self) ∧
      y.network = x.network := by
  refine ⟨?_, redistribute_network h⟩
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i o ho
      have := process_attr ho hc hp
      simp only [pure, Except.pure, Except.ok.injEq] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp only [attrOf, Bgp.fromMainRib, Prod.mk.injEq] at this
        obtain ⟨_, h2⟩ := this
        cases hb : o.output.bgp with
        | none => rw [hb] at h2; simp at h2
        | some b =>
          rw [hb] at h2
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
          exact ⟨b, rfl, h2.1, h2.2.1, h2.2.2⟩
      · cases h

theorem redistribute_bound {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y))
    (hs : (accCall c policyFuel pol).safe = true) :
    (accCall c policyFuel pol).accepted.holds x.network := by
  unfold Bgp.redistribute at h
  cases hx : x.isBgpRoute with
  | true => simp [hx, pure, Except.pure] at h
  | false =>
    simp only [hx, bind, Except.bind] at h
    revert h
    generalize hpr : Policy.process _ pol _ = res
    intro h
    cases res with
    | error e => simp at h
    | ok o =>
      cases hacc : o.accepted with
      | false => simp [hacc, pure, Except.pure] at h
      | true =>
        have := accepts_bound hpr hacc hs
        exact this

theorem set_keep {acc : Array Route} {i : Nat} {a y : Route} (hi : i < acc.size)
    (hnet : acc[i].network = a.network) (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i a, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  rw [Array.set!_eq_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    exact ⟨a, Array.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp [Array.getElem_setIfInBounds hi]⟩,
      hnet.symm⟩
  · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simp [hj], Array.getElem_setIfInBounds_ne hj hij⟩, rfl⟩

theorem fold_net (f : Array Route → Route → Array Route)
    (hf : ∀ acc a, (∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) ∧
      ∃ y' ∈ f acc a, y'.network = a.network) (x : Route) :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).2
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := (hf acc a).1 y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_net _ ?_ x _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨a, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    split
    · refine ⟨fun y hy => set_keep hlt hp.1 hy, ?_⟩
      obtain ⟨y', hy', hn⟩ := set_keep hlt hp.1 (Array.getElem_mem hlt)
      exact ⟨y', hy', hn.trans hp.1⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hp.1⟩⟩

/-! ## The main RIB keeps routes of key `(0, 0)` -/

theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (ha : c.admin = 0)
    (hm : c.metric = 0) (hnr : c.nonRouting = false) : c ∈ mainRib rs := by
  unfold mainRib bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-! ## AS-path lengths and preference -/

theorem length_cons_single (a : Nat) (p : AsPath) :
    AsPath.length (#[AsSet.single a] ++ p) = AsPath.length p + 1 := by
  simp only [AsPath.length, Array.filter_append, Array.size_append]
  have : (#[AsSet.single a].filter fun x => !x.confederation).size = 1 := by
    simp [AsSet.single]
  omega

/-- Of two learned eBGP routes with the default weight and local preference, the one with the
shorter AS path wins. -/
theorem prefCmp_shorter {s c : Route} {bs bc : BgpAttrs} (hs : s.bgp = some bs) (hc : c.bgp = some bc)
    (hws : bs.weight = 0) (hwc : bc.weight = 0) (hls : bs.localPreference = 100)
    (hlc : bc.localPreference = 100) (hps : s.protocol = .bgp) (hpc : c.protocol = .bgp)
    (hlen : bs.asPath.length < bc.asPath.length) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 : Bgp.cmpLower bc.asPath.length bs.asPath.length = -1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher, hlen, Nat.lt_asymm hlen]
  have h2 : Bgp.cmpLower bs.asPath.length bc.asPath.length = 1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher, hlen, Nat.lt_asymm hlen]
  constructor
  · simp [Bgp.prefCmp, hs, hc, hws, hwc, hls, hlc, hps, hpc, Bgp.cmpHigher, h1,
      Bgp.aggregatePreference]
  · simp [Bgp.prefCmp, hs, hc, hws, hwc, hls, hlc, hps, hpc, Bgp.cmpHigher, h2,
      Bgp.aggregatePreference]


theorem importRoute_eq' {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} {nhip : Ip}
    (hpol : s.localEnd.af.importPolicy = none) (hb : r.bgp = some attrs)
    (hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = false) (hnh : r.nextHopIp? = some nhip) :
    ∃ z, Bgp.importRoute c s r = .ok (some z) ∧ z.nextHop = .ip nhip ∧
      z.protocol = (if s.isEbgp then .bgp else .ibgp) ∧ z.network = r.network ∧
      z.bgp.map (·.receivedFrom) = some (.ip s.remoteIp) ∧ z.bgp.map (·.pathId) = some attrs.pathId :=
  ⟨_, importRoute_eq hpol hb hc hnh, rfl, rfl, rfl, rfl, rfl⟩

end LeanBatfish.Model
