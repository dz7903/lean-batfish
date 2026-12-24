import experiments.fattree.runs.trial.Checks

/-!
# How a route for the destination moves over one session, in these networks
-/

namespace FatTree.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

theorem exportShape_eq {p : RoutingPolicy} (h : exportShape p = true) :
    p.statements = #[.ifThen (.call commonName) #[.static .exitAccept] #[.static .exitReject]] := by
  obtain ⟨n, ⟨l⟩⟩ := p
  unfold exportShape at h
  simp only at h ⊢
  match l, h with
  | [.ifThen (.call n') ⟨ts⟩ ⟨fs⟩], h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    match ts, fs, h with
    | [.static .exitAccept], [.static .exitReject], _ => rfl

theorem commonShape_eq {p : RoutingPolicy} (h : commonShape p = true) :
    p.statements = #[.static .returnTrue] := by
  obtain ⟨n, ⟨l⟩⟩ := p
  unfold commonShape at h
  simp only at h ⊢
  match l, h with
  | [.static .returnTrue], _ => rfl

theorem process_export {ctx : Context} {p q : RoutingPolicy} {out : Route}
    (hp : exportShape p = true) (hq : ctx.config.routingPolicies.find? commonName = some q)
    (hqs : commonShape q = true) :
    process ctx p out = .ok { accepted := true, output := out } := by
  have hp := exportShape_eq hp
  have hqs := commonShape_eq hqs
  obtain ⟨pn, ps⟩ := p
  obtain ⟨qn, qs⟩ := q
  simp only at hp hqs
  subst hp hqs
  simp only [process, policyFuel, callPolicy.eq_2, ← Array.forIn_toList, List.forIn_cons,
    List.forIn_nil]
  rw [show (255:Nat) = 254+1 from rfl, exec.eq_3]
  rw [show (254:Nat) = 253+1 from rfl, eval.eq_3]
  simp only [hq, lookupPolicy, StateT.run, ReaderT.run, bind, StateT.bind, ReaderT.bind, pure,
    StateT.pure, ReaderT.pure, Except.bind, Except.pure, get, modify, modifyGet,
    MonadState.modifyGet, getThe, MonadStateOf.get, StateT.get, read, readThe,
    MonadReaderOf.read, ReaderT.read, liftM, monadLift, MonadLift.monadLift]
  rfl


theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} {y : Route}
    (hc : exportOkB c s.localEnd.af.exportPolicy = true) :
    Bgp.exportRoute c s y =
      .ok ((Bgp.preExport s y).map fun pre => Bgp.postExport s y.nextHopIp? pre) := by
  unfold exportOkB at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  split at h1
  · rename_i p hp
    split at h2
    · rename_i q hq
      unfold Bgp.exportRoute
      cases hpre : Bgp.preExport s y with
      | none => rfl
      | some pre =>
        simp only [hp, Option.map_some]
        rw [process_export (ctx := Bgp.policyContext c s .out y) h1 hq h2]
        rfl
    · cases h2
  · cases h1

theorem preExport_spec {s : Bgp.Session} {y pre : Route} (h : Bgp.preExport s y = some pre) :
    pre.asPath = y.asPath ∧ pre.nextHop = .discard ∧ pre.generated = y.generated ∧
      pre.network = y.network ∧ pre.bgp.isSome := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, _, _, _, _, _, _, _, _, _, _, cl, _, h⟩ := h
  subst h
  simp [Route.asPath, ha]

theorem preExport_some {s : Bgp.Session} {y : Route} {a : BgpAttrs} (ha : y.bgp = some a)
    (he : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : a.communities.contains Bgp.noAdvertise = false)
    (hne : a.communities.contains Bgp.noExport = false) :
    ∃ pre, Bgp.preExport s y = some pre := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [ha, he, hm, hna, hne, Bgp.allowAsPathOut, guard, failure]


theorem postExport_spec {s : Bgp.Session} {nh : Option Ip} {pre : Route}
    (he : s.isEbgp = true) (hc1 : s.localEnd.af.capabilities.sendCommunity = false)
    (hc2 : s.localEnd.af.capabilities.sendExtendedCommunity = false)
    (hnh : pre.nextHop = .discard) :
    let x := Bgp.postExport s nh pre
    x.asPath = #[AsSet.single s.localAs] ++ pre.asPath ∧ x.nextHop = .ip s.localIp ∧
      x.generated = pre.generated ∧ x.network = pre.network ∧
      ∃ a, x.bgp = some a ∧ a.communities = {} ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
        a.asPath = #[AsSet.single s.localAs] ++ pre.asPath := by
  simp [Bgp.postExport, he, hc1, hc2, hnh, Route.asPath, Route.nextHopIp?, Bgp.dropNonTransitive,
    CommunitySet.filter, BgpAttrs.defaultLocalPreference]
  cases pre.bgp <;> rfl

/-- The route a router imports over session `s`, when it has no import policy. -/
def imported (s : Bgp.Session) (x : Route) (a : BgpAttrs) (nh : Ip) : Route :=
  { x with
      admin := Bgp.adminCost s.localEnd.process .bgp, nextHop := .ip nh, protocol := .bgp
      bgp := some { a with
        receivedFrom := .ip s.remoteIp, srcProtocol := some .bgp, originMechanism := .learned
        receivedFromRouteReflectorClient := false } }

theorem importRoute_eq {c : Configuration} {s : Bgp.Session} {x : Route} {a : BgpAttrs} {nh : Ip}
    (he : s.isEbgp = true) (hp : s.localEnd.af.importPolicy = none) (ha : x.bgp = some a)
    (hnh : x.nextHop = .ip nh) :
    Bgp.importRoute c s x =
      .ok (if Bgp.AsPath.containsAs a.asPath s.localAs then none else some (imported s x a nh)) := by
  unfold Bgp.importRoute
  simp only [ha, hp, he, Route.nextHopIp?, hnh]
  split <;> simp_all [imported, pure, Except.pure]


/-- What a router sends over a session without add-path, generated routes or main-RIB export:
the exports of its best paths. -/
theorem exports_iff {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    (hrib : k.config.exportBgpFromBgpRib = true) (hai : s.advertiseInactive = true) (x : Route) :
    x ∈ xs ↔ ∃ y ∈ ks.bgpBest, Bgp.exportRoute k.config s y = .ok (some x) := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, hgens, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  rw [hgen] at hgens
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hgens
  subst hgens hx
  simp only [Array.foldl_empty]
  unfold Router.exportPairs at hpairs
  simp only [hp, hrib, hap, hai, Bool.true_or, ite_true, Bool.false_eq_true, ite_false] at hpairs
  obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Array.append_empty] at hpairs
  subst hpairs
  constructor
  · intro hxs
    obtain ⟨⟨y, e⟩, hpe, zs, hzs, hx⟩ := mem_collect hsent hxs
    simp only [hap, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
    subst hzs
    simp only [Array.mem_singleton] at hx
    subst hx
    obtain ⟨y', hy', ws, hws, hpe⟩ := mem_collect hfrom (Array.mem_toList_iff.mp hpe)
    obtain ⟨o, ho, hws⟩ := bind_ok hws
    simp only [pure, Except.pure, Except.ok.injEq] at hws
    subst hws
    cases o with
    | none => simp at hpe
    | some e' =>
      simp only [Option.map_some, Option.toArray_some, Array.mem_singleton, Prod.mk.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      exact ⟨y, Array.mem_toList_iff.mp hy', ho⟩
  · rintro ⟨y, hy, he⟩
    have hpr : (y, x) ∈ fromRib := by
      refine collect_mem hfrom (x := y) (zs := #[(y, x)]) (Array.mem_toList_iff.mpr hy) ?_ (by simp)
      simp [he, bind, Except.bind, pure, Except.pure]
    refine collect_mem hsent (x := (y, x)) (zs := #[x]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
    simp only [hap]
    rfl

end FatTree.VF
