import experiments.fattree.runs.trial.Inv

/-!
# What a session does with a route for the prefix

`process_sound` brings `absProcess` to `Policy.process`. `link_good`: a route that a session
carries from a good route at the sender is good at the receiver (`linkSafe`). `link_open`: a
session that `linkOpen` opens carries a good route.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem process_sound {E : AEnv} {ctx : Context} {pol : RoutingPolicy} {acc : Bool}
    {A : List Community} {o0 : Route} (hc : CtxOk E ctx) (habs : absProcess E pol = some (acc, A))
    (hb : o0.bgp.isSome = true) (hcomm : o0.communities = ctx.original.communities) :
    ∃ out, Policy.process ctx pol o0 = .ok ⟨acc, out⟩ ∧ Frame o0 out ∧
      ∀ c, out.communities.contains c = true ↔
        (ctx.original.communities.contains c = true ∨ c ∈ A) := by
  unfold absProcess at habs
  split at habs
  · rename_i r A0 h0
    simp only [Option.some.injEq, Prod.mk.injEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    have hs : SInv ctx o0 [] { output := o0 } :=
      ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, hb, rfl, rfl, rfl⟩, fun c => by simp [hcomm]⟩
    obtain ⟨s', h1, h2⟩ := (sound E ctx hc o0 policyFuel).2.2.1 pol [] _ r A0 hs h0
    refine ⟨s'.output, ?_, h2.frame, h2.comms⟩
    unfold Policy.process
    simp only [runP] at h1
    rw [h1]
    simp [pure, Except.pure, bind, Except.bind, h2.sup]
  · cases habs

/-- Adding communities to a route whose communities are known. -/
theorem sat_add {kn : Community → Option Bool} {A : List Community} {r z : Route}
    (hr : Sat kn r) (hz : ∀ c, z.communities.contains c = true ↔ (r.communities.contains c = true ∨ c ∈ A)) :
    Sat (knAdd kn A) z := by
  intro c b h
  unfold knAdd at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    exact (hz c).mpr (Or.inr hc)
  · rename_i hc
    have := hr c b h
    cases b
    · cases hzc : z.communities.contains c
      · rfl
      · have := (hz c).mp hzc
        simp_all
    · exact (hz c).mpr (Or.inl this)


/-- What pre-export keeps. -/
theorem preExport_facts {s : Bgp.Session} {x pre : Route} (h : Bgp.preExport s x = some pre) :
    pre.communities = x.communities ∧ pre.bgp.isSome = true ∧ pre.nextHop = .discard ∧
      pre.network = x.network ∧ pre.nonRouting = false ∧ pre.asPath = x.asPath ∧
      pre.generated = x.generated ∧ pre.protocol = (if s.isEbgp then .bgp else .ibgp) := by
  unfold Bgp.preExport at h
  cases hb : x.bgp with
  | none => simp [hb] at h
  | some attrs =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    simp only [bind, Option.bind] at h
    repeat' split at h
    all_goals first
      | (have h' := Option.some.inj h; subst h'
         simp [Route.communities, Route.asPath, hb]; done)
      | (simp at h; done)
      | (subst h; simp_all [Route.communities, Route.asPath]; done)
      | (have h' := Option.some.inj h; subst h'; simp_all [Route.communities, Route.asPath]; done)

/-- What an export accepted by a policy that `absProcess` decides gives. -/
theorem export_sound {c : Configuration} {s : Bgp.Session} {x y : Route}
    {kn : Community → Option Bool} {pol : RoutingPolicy} {acc : Bool} {A : List Community}
    (huse : useOutputAttributesFor c = false)
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hkn : Sat kn x) (habs : absProcess ⟨c, kn, noPfx⟩ pol = some (acc, A))
    (hproto : x.protocol ≠ .aggregate)
    (hy : Bgp.exportRoute c s x = .ok (some y)) :
    acc = true ∧ y.network = x.network ∧ y.bgp.isSome = true ∧ y.generated = x.generated ∧
      y.nonRouting = false ∧ y.protocol = (if s.isEbgp then .bgp else .ibgp) ∧
      (s.isEbgp = true → y.nextHop = .ip s.localIp) ∧
      y.asPath = (if s.isEbgp then #[AsSet.single s.localAs] ++ x.asPath else x.asPath) ∧
      (s.localEnd.af.capabilities.sendCommunity = true → ∀ c', c'.isStandard = true →
        (y.communities.contains c' = true ↔ (x.communities.contains c' = true ∨ c' ∈ A))) := by
  unfold Bgp.exportRoute at hy
  cases hpre : Bgp.preExport s x with
  | none => simp [hpre, pure, Except.pure] at hy
  | some pre =>
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := preExport_facts hpre
    have hc : CtxOk ⟨c, kn, noPfx⟩ (Bgp.policyContext c s .out x) :=
      ⟨rfl, huse, rfl, hkn, (fun _ _ h => by simp [noPfx] at h), (fun _ _ h => by simp [noPfx] at h)⟩
    obtain ⟨out, hout, hf, hcomm⟩ := process_sound hc habs p2 p1
    replace hcomm : ∀ c, out.communities.contains c = true ↔ (x.communities.contains c = true ∨ c ∈ A) := hcomm
    simp only [hpre, hpol, hout, bind, Except.bind, pure, Except.pure] at hy
    cases hacc : acc
    · simp [hacc] at hy
    · simp only [hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
        Option.some.injEq] at hy
      subst hy
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf
      have hnh : out.nextHopIp? = none := by simp [Route.nextHopIp?, f2, p3]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp f5
      have hprot : out.protocol ≠ .aggregate := by
        rw [f3, p8]; split <;> simp
      refine ⟨rfl, by simp [Bgp.postExport, f1, p4], by simp [Bgp.postExport], by
        simp [Bgp.postExport, f8, p7], by simp [Bgp.postExport, f6, p5], ?_, ?_, ?_, ?_⟩
      · simp only [Bgp.postExport, f3, p8]; split <;> simp
      · intro he; simp [Bgp.postExport, hnh, he]
      · simp only [Bgp.postExport, Route.asPath, hb, Option.getD_some, Option.map_some]
        have : out.asPath = b.asPath := by simp [Route.asPath, hb]
        rw [← this, f4, p6]
        split <;> rfl
      · intro hsc c' hst
        rw [← hcomm c']
        have hcs : out.communities = b.communities := by simp [Route.communities, hb]
        rw [hcs]
        have htr : c'.isTransitive = true := by
          cases c' <;> simp_all [Community.isStandard, Community.isTransitive]
        simp only [Bgp.postExport, Route.communities, hb, Option.getD_some, Option.map_some, hsc,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split <;> split <;>
          simp [CommunitySet.contains, CommunitySet.filter, Bgp.dropNonTransitive, Array.contains_iff_mem,
            Array.mem_filter, hst, htr]


/-- The frame of an imported route. -/
structure ImportFrame (s : Bgp.Session) (y z : Route) : Prop where
  network : z.network = y.network
  bgp : z.bgp.isSome = true
  generated : z.generated = y.generated
  nonRouting : z.nonRouting = y.nonRouting
  protocol : z.protocol = (if s.isEbgp then .bgp else .ibgp)
  asPath : z.asPath = y.asPath
  nextHop : ∀ nh, y.nextHopIp? = some nh → z.nextHop = .ip nh
  notMine : Bgp.AsPath.containsAs y.asPath s.localAs = false

/-- What an import gives, with no import policy. -/
theorem import_none {c : Configuration} {s : Bgp.Session} {y z : Route}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none)
    (hz : Bgp.importRoute c s y = .ok (some z)) :
    ImportFrame s y z ∧ z.communities = y.communities := by
  unfold Bgp.importRoute at hz
  cases hb : y.bgp with
  | none => simp [hb, pure, Except.pure] at hz
  | some attrs =>
    simp only [hb] at hz
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at hz
    · cases hn : y.nextHopIp? with
      | none => simp [hc, hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hz
      | some nh =>
        simp only [hc, hn, hpol, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hz
        subst hz
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp [Route.asPath, hb], fun nh' h => ?_, ?_⟩, ?_⟩
        · rw [hn] at h; cases h; rfl
        · simpa [Route.asPath, hb] using hc
        · simp [Route.communities, hb]

/-- What an import gives, through a policy that `absProcess` decides. -/
theorem import_sound {c : Configuration} {s : Bgp.Session} {y z : Route}
    {kn : Community → Option Bool} {pfx : PrefixSetExpr → Option Bool} {pol : RoutingPolicy}
    {acc : Bool} {A : List Community}
    (huse : useOutputAttributesFor c = false)
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hkn : Sat kn y) (habs : absProcess ⟨c, kn, pfx⟩ pol = some (acc, A))
    (hpe : ∀ sp b, pfx (.explicit sp) = some b → sp.containsPrefix y.network = b)
    (hpn : ∀ name b, pfx (.named name) = some b →
      ∃ l, c.routeFilterLists.find? name = some l ∧ l.permits y.network = b)
    (hz : Bgp.importRoute c s y = .ok (some z)) :
    acc = true ∧ ImportFrame s y z ∧
      ∀ c', z.communities.contains c' = true ↔ (y.communities.contains c' = true ∨ c' ∈ A) := by
  unfold Bgp.importRoute at hz
  cases hb : y.bgp with
  | none => simp [hb, pure, Except.pure] at hz
  | some attrs =>
    simp only [hb] at hz
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at hz
    · cases hn : y.nextHopIp? with
      | none => simp [hc, hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hz
      | some nh =>
        have hctx : CtxOk ⟨c, kn, pfx⟩ (Bgp.policyContext c s .in y) :=
          ⟨rfl, huse, rfl, hkn, hpe, hpn⟩
        obtain ⟨out, hout, hf, hcomm⟩ := process_sound hctx habs (o0 := { y with
          admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp)
          nextHop := .ip nh, protocol := if s.isEbgp then .bgp else .ibgp
          bgp := some { attrs with receivedFrom := .ip s.remoteIp
                                   srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
                                   originMechanism := .learned
                                   receivedFromRouteReflectorClient :=
                                     !s.isEbgp && s.localEnd.af.routeReflectorClient } })
          rfl (by simp [Route.communities, hb, Bgp.policyContext])
        simp only [hc, hn, hpol, hout, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
          pure, Except.pure] at hz
        cases hacc : acc
        · simp [hacc] at hz
        · simp only [hacc, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at hz
          subst hz
          obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf
          refine ⟨rfl, ⟨f1, f5, f8, f6, f3, ?_, fun nh' h => ?_, ?_⟩, hcomm⟩
          · rw [f4]; simp [Route.asPath, hb]
          · rw [hn] at h; cases h; exact f2
          · simpa [Route.asPath, hb] using hc


/-- The knowledge after export, on a route whose standard communities are those of `x` and `A`. -/
theorem sat_export {kn : Community → Option Bool} {A : List Community} {x y : Route} {send : Bool}
    (hx : Sat kn x)
    (hy : send = true → ∀ c', c'.isStandard = true →
      (y.communities.contains c' = true ↔ (x.communities.contains c' = true ∨ c' ∈ A))) :
    Sat (if send then (fun c => if c.isStandard then knAdd kn A c else none) else fun _ => none) y := by
  intro c b h
  cases hs : send
  · simp [hs] at h
  · simp only [hs, ↓reduceIte] at h
    split at h
    · rename_i hst
      have hy' := hy hs c hst
      unfold knAdd at h
      split at h
      · rename_i hc; simp only [Option.some.injEq] at h; subst h; exact hy'.mpr (Or.inr hc)
      · rename_i hc
        have := hx c b h
        cases b
        · cases hyc : y.communities.contains c
          · rfl
          · have := hy'.mp hyc; simp_all
        · exact hy'.mpr (Or.inl this)
    · cases h

theorem path_cons {t t' : Nat} {x : Route} {a : Nat} {P : AsPath}
    (hx : ∀ s ∈ x.asPath, ∀ b ∈ s.asns, b < 4200000000 ∨ t' < asTier b) (ht : t < t')
    (ha : t < asTier a) (hP : P = #[AsSet.single a] ++ x.asPath) :
    ∀ s ∈ P, ∀ b ∈ s.asns, b < 4200000000 ∨ t < asTier b := by
  subst hP
  intro s hs b hb
  rcases Array.mem_append.mp hs with hs | hs
  · simp only [Array.mem_singleton] at hs; subst hs
    simp only [AsSet.single, Array.mem_singleton] at hb; subst hb
    exact Or.inr ha
  · rcases hx s hs b hb with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

/-- **Safety of a session**: what it carries from a good route at the sender is good at `v`. -/
theorem link_good {N : Network} {S : List Nat} {v : Fin N.size} {l : BgpLink}
    (hsafe : linkSafe N S v l = true) (hs : l.sender < N.size)
    (huse_u : useOutputAttributesFor N.routers[l.sender].config = false)
    (huse_v : useOutputAttributesFor N.routers[v].config = false)
    {x y z : Route} (hx : Good S (tierN N ⟨l.sender, hs⟩) x)
    (hy : Bgp.exportRoute N.routers[l.sender].config l.session.reverse x = .ok (some y))
    (hz : Bgp.importRoute N.routers[v].config l.session y = .ok (some z)) :
    Good S (tierN N v) z ∧ z.network = x.network := by
  unfold linkSafe at hsafe
  simp only [hs, ↓reduceDIte] at hsafe
  generalize hres : linkRes N S v l = res at hsafe
  unfold linkRes at hres
  simp only [hs, ↓reduceDIte] at hres
  have hproto : x.protocol ≠ .aggregate := by rw [hx.proto]; simp
  have finish : ∀ kn, res = some (some kn) → Sat kn z → ImportFrame l.session y z →
      y.network = x.network → y.generated = x.generated → y.nonRouting = false →
      y.asPath = (if l.session.reverse.isEbgp then
        #[AsSet.single l.session.reverse.localAs] ++ x.asPath else x.asPath) →
      Good S (tierN N v) z ∧ z.network = x.network := by
    intro kn hk hsat hf hyn hyg hynr hyp
    subst hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
    obtain ⟨⟨⟨⟨hg, htv⟩, heb⟩, has⟩, hat⟩ := hsafe
    simp only [Bgp.Session.reverse, heb, ↓reduceIte] at hyp
    refine ⟨⟨hf.bgp, by rw [hf.generated, hyg, hx.gen], by rw [hf.protocol, heb]; rfl,
      by rw [hf.nonRouting, hynr], goodKn_sound hg hsat, ?_⟩, by rw [hf.network, hyn]⟩
    rw [hf.asPath]
    exact path_cons hx.path htv hat hyp
  split at hres
  · subst hres; simp at hsafe
  · rename_i pol hpol
    split at hres
    · subst hres; simp at hsafe
    · rename_i A1 habs
      have := (export_sound huse_u hpol hx.sat habs hproto hy).1
      cases this
    · rename_i A1 habs
      obtain ⟨-, e1, e2, e3, e4, e5, e6, e7, e8⟩ := export_sound huse_u hpol hx.sat habs hproto hy
      have hsat1 := sat_export hx.sat e8
      split at hres
      · rename_i hipol
        subst hres
        obtain ⟨hf, hc⟩ := import_none hipol hz
        exact finish _ rfl (fun c b h => by rw [hc]; exact hsat1 c b h) hf e1 e3 e4 e7
      · rename_i ipol hipol
        split at hres
        · subst hres; simp at hsafe
        · rename_i A2 habs2
          have := (import_sound huse_v hipol hsat1 habs2 (fun _ _ h => by simp [noPfx] at h) (fun _ _ h => by simp [noPfx] at h) hz).1
          cases this
        · rename_i A2 habs2
          subst hres
          obtain ⟨-, hf, hc⟩ := import_sound huse_v hipol hsat1 habs2 (fun _ _ h => by simp [noPfx] at h) (fun _ _ h => by simp [noPfx] at h) hz
          exact finish _ rfl (sat_add hsat1 hc) hf e1 e3 e4 e7


theorem not_containsAs {P : AsPath} {asn : Nat} (h : ∀ s ∈ P, ∀ a ∈ s.asns, a ≠ asn) :
    Bgp.AsPath.containsAs P asn = false := by
  unfold Bgp.AsPath.containsAs Bgp.AsSet.contains
  rw [Bool.eq_false_iff]
  intro hc
  simp only [Array.any_eq_true, Array.contains_iff_mem] at hc
  obtain ⟨i, hi, hm⟩ := hc
  exact h _ (Array.getElem_mem hi) asn hm rfl

theorem knAt_noAdv (S : List Nat) (t : Nat) : knAt S t Bgp.noAdvertise = some false := by
  unfold knAt
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem knAt_noExp (S : List Nat) (t : Nat) : knAt S t Bgp.noExport = some false := by
  unfold knAt
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

/-- Pre-export lets a good route through. -/
theorem preExport_some {s : Bgp.Session} {x : Route} {S : List Nat} {t : Nat} (hx : Good S t x)
    (heb : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut ≠ .exceptReceivedFrom)
    (hpeer : ∀ s' ∈ x.asPath, ∀ a ∈ s'.asns, a ≠ s.remoteAs) :
    ∃ pre, Bgp.preExport s x = some pre := by
  obtain ⟨attrs, hb⟩ := Option.isSome_iff_exists.mp hx.bgp
  have hadv : attrs.communities.contains Bgp.noAdvertise = false := by
    have := hx.sat Bgp.noAdvertise false (knAt_noAdv S t)
    simpa [Route.communities, hb] using this
  have hexp : attrs.communities.contains Bgp.noExport = false := by
    have := hx.sat Bgp.noExport false (knAt_noExp S t)
    simpa [Route.communities, hb] using this
  have hpath : x.asPath = attrs.asPath := by simp [Route.asPath, hb]
  have hallow : Bgp.allowAsPathOut attrs.asPath s.remoteAs s.localEnd.af.capabilities.allowRemoteAsOut = true := by
    rw [← hpath]
    have hc := not_containsAs hpeer
    cases hm : s.localEnd.af.capabilities.allowRemoteAsOut with
    | always => rfl
    | exceptReceivedFrom => rfl
    | never => simp [Bgp.allowAsPathOut, hc]
    | exceptFirst =>
      simp only [Bgp.allowAsPathOut]
      split
      · rfl
      · rename_i s0 h0
        have hm0 := Array.mem_of_getElem? h0
        simp only [Bgp.AsSet.contains, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff]
        intro hcon
        exact hpeer s0 hm0 _ (Array.contains_iff_mem.mp hcon) rfl
  unfold Bgp.preExport
  simp [hb, hadv, hexp, heb, hallow, hmode, hx.proto, Bgp.preExport.reflectedClusterList, guard]


/-- An import that the policy accepts, or with no policy, gives a route. -/
theorem import_some {c : Configuration} {s : Bgp.Session} {y : Route} {attrs : BgpAttrs} {nh : Ip}
    (hb : y.bgp = some attrs) (hc : Bgp.AsPath.containsAs y.asPath s.localAs = false)
    (hn : y.nextHopIp? = some nh)
    (hpol : ∀ pol, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol →
      ∃ out, Policy.process (Bgp.policyContext c s .in y) pol
        { y with
          admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp)
          nextHop := .ip nh, protocol := if s.isEbgp then .bgp else .ibgp
          bgp := some { attrs with receivedFrom := .ip s.remoteIp
                                   srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
                                   originMechanism := .learned
                                   receivedFromRouteReflectorClient :=
                                     !s.isEbgp && s.localEnd.af.routeReflectorClient } } =
        .ok ⟨true, out⟩) :
    ∃ z, Bgp.importRoute c s y = .ok (some z) := by
  have hc' : Bgp.AsPath.containsAs attrs.asPath s.localAs = false := by
    simpa [Route.asPath, hb] using hc
  unfold Bgp.importRoute
  cases hp : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | none => simp [hb, hc', hn, hp, pure, Except.pure]
  | some pol =>
    obtain ⟨out, hout⟩ := hpol pol hp
    simp [hb, hc', hn, hp, hout, bind, Except.bind, pure, Except.pure]

/-- **Progress over a session**: a session that `linkOpen` opens carries a good route. -/
theorem link_open {N : Network} {S : List Nat} {v : Fin N.size} {l : BgpLink}
    (hopen : linkOpen N S v l = true) (hsafe : linkSafe N S v l = true) (hs : l.sender < N.size)
    (huse_u : useOutputAttributesFor N.routers[l.sender].config = false)
    (huse_v : useOutputAttributesFor N.routers[v].config = false)
    {x : Route} (hx : Good S (tierN N ⟨l.sender, hs⟩) x) :
    ∃ y z, Bgp.exportRoute N.routers[l.sender].config l.session.reverse x = .ok (some y) ∧
      Bgp.importRoute N.routers[v].config l.session y = .ok (some z) ∧
      z.network = x.network ∧ z.nextHop = .ip l.session.remoteIp := by
  unfold linkSafe at hsafe
  unfold linkOpen at hopen
  simp only [hs, ↓reduceDIte] at hsafe hopen
  generalize hres : linkRes N S v l = res at hsafe hopen
  unfold linkRes at hres
  simp only [hs, ↓reduceDIte] at hres
  have hproto : x.protocol ≠ .aggregate := by rw [hx.proto]; simp
  split at hres
  · subst hres; simp at hopen
  · rename_i pol hpol
    split at hres
    · subst hres; simp at hopen
    · subst hres; simp at hopen
    · rename_i A1 habs
      -- the facts the checks give
      have hres' : ∃ kn, res = some (some kn) := by
        cases res with
        | none => simp at hopen
        | some r => cases r with
          | none => simp at hopen
          | some kn => exact ⟨kn, rfl⟩
      obtain ⟨kn, rfl⟩ := hres'
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hsafe hopen
      obtain ⟨⟨⟨⟨hg, htv⟩, heb⟩, has⟩, hat⟩ := hsafe
      obtain ⟨⟨⟨htu, hla⟩, hlt⟩, hmode⟩ := hopen
      -- export
      have hpeer : ∀ s' ∈ x.asPath, ∀ a ∈ s'.asns, a ≠ l.session.reverse.remoteAs := by
        intro s' hs' a ha hae
        simp only [Bgp.Session.reverse] at hae
        subst hae
        rcases hx.path s' hs' _ ha with h | h
        · exact absurd hla (Nat.not_le.mpr h)
        · omega
      obtain ⟨pre, hpre⟩ := preExport_some hx (by simpa [Bgp.Session.reverse] using heb) hmode hpeer
      obtain ⟨p1, p2, -, -, -, -, -, -⟩ := preExport_facts hpre
      have hc : CtxOk ⟨N.routers[l.sender].config, knAt S (tierN N ⟨l.sender, hs⟩), noPfx⟩
          (Bgp.policyContext N.routers[l.sender].config l.session.reverse .out x) :=
        ⟨rfl, huse_u, rfl, hx.sat, (fun _ _ h => by simp [noPfx] at h),
          (fun _ _ h => by simp [noPfx] at h)⟩
      obtain ⟨out, hout, -, -⟩ := process_sound hc habs p2 p1
      have hy : Bgp.exportRoute N.routers[l.sender].config l.session.reverse x =
          .ok (some (Bgp.postExport l.session.reverse x.nextHopIp? out)) := by
        unfold Bgp.exportRoute
        simp [hpre, hpol, hout, bind, Except.bind, pure, Except.pure]
      obtain ⟨-, e1, e2, e3, e4, e5, e6, e7, e8⟩ := export_sound huse_u hpol hx.sat habs hproto hy
      generalize Bgp.postExport l.session.reverse x.nextHopIp? out = y at hy e1 e2 e3 e4 e5 e6 e7 e8
      have hebr : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using heb
      have hnh := e6 hebr
      simp only [hebr, ↓reduceIte] at e7
      have hsat1 := sat_export hx.sat e8
      obtain ⟨attrs, hb⟩ := Option.isSome_iff_exists.mp e2
      have hcont : Bgp.AsPath.containsAs y.asPath l.session.localAs = false := by
        apply not_containsAs
        intro s' hs' a ha hae
        subst hae
        rw [e7] at hs'
        rcases Array.mem_append.mp hs' with hs' | hs'
        · simp only [Array.mem_singleton] at hs'; subst hs'
          simp only [AsSet.single, Array.mem_singleton, Bgp.Session.reverse] at ha
          rw [ha] at hlt; omega
        · rcases hx.path s' hs' _ ha with h | h
          · exact absurd hla (Nat.not_le.mpr h)
          · omega
      have hn : y.nextHopIp? = some l.session.remoteIp := by
        simp [Route.nextHopIp?, hnh, Bgp.Session.reverse]
      split at hres
      · rename_i hipol
        obtain ⟨z, hz⟩ := import_some hb hcont hn (fun pol h => by rw [hipol] at h; cases h)
        obtain ⟨hf, -⟩ := import_none hipol hz
        exact ⟨y, z, hy, hz, by rw [hf.network, e1], hf.nextHop _ hn⟩
      · rename_i ipol hipol
        split at hres
        · cases hres
        · cases hres
        · rename_i A2 habs2
          have hc2 : CtxOk ⟨N.routers[v].config, _, noPfx⟩
              (Bgp.policyContext N.routers[v].config l.session .in y) :=
            ⟨rfl, huse_v, rfl, hsat1, (fun _ _ h => by simp [noPfx] at h),
              (fun _ _ h => by simp [noPfx] at h)⟩
          obtain ⟨z, hz⟩ := import_some hb hcont hn (fun pol h => by
            rw [hipol] at h; cases h
            exact Exists.imp (fun out h => h.1) (process_sound hc2 habs2 (by rfl)
              (by simp [Route.communities, hb, Bgp.policyContext])))
          obtain ⟨-, hf, -⟩ := import_sound huse_v hipol hsat1 habs2 (fun _ _ h => by simp [noPfx] at h) (fun _ _ h => by simp [noPfx] at h) hz
          exact ⟨y, z, hy, hz, by rw [hf.network, e1], hf.nextHop _ hn⟩

end FatTree.Exits.K40.Sol
