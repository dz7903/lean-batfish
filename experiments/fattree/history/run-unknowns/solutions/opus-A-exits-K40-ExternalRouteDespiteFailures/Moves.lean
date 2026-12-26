import experiments.fattree.runs.trial.AbsPolicy

/-! # Export and import of BGP routes, with the abstract interpreter -/

namespace FatTreeProof

open LeanBatfish Policy

theorem contains_filter (cs : CommunitySet) (p : Community → Bool) (x : Community) :
    (cs.filter p).contains x = (p x && cs.contains x) := by
  unfold CommunitySet.filter CommunitySet.contains
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem, Array.mem_filter, Bool.and_eq_true]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- The abstract environment of a policy run on a route whose memberships are `known`. -/
def envOf (c : Configuration) (known : List (Community × Bool))
    (pfx : PrefixSetExpr → Option Bool := fun _ => none) : AEnv :=
  { cfg := c, known, pfx }

/-- The abstract export over session `s` from configuration `c`: whether the export policy
accepts, and what it does to the communities. -/
def absExport (c : Configuration) (s : Bgp.Session) (known : List (Community × Bool)) :
    Option (Bool × AState) :=
  match c.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => none
  | some pol => (aCall (envOf c known) policyFuel pol none).map fun (r, a) => (r.value, a)

/-- The abstract import over session `s` (seen from the receiver) into configuration `c`. -/
def absImport (c : Configuration) (s : Bgp.Session) (known : List (Community × Bool))
    (pfx : PrefixSetExpr → Option Bool := fun _ => none) : Option (Bool × AState) :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | none => some (true, none)
  | some pol => (aCall (envOf c known pfx) policyFuel pol none).map fun (r, a) => (r.value, a)

/-- The session settings the fabric uses. -/
structure SessionOk (c : Configuration) (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  sendComm : s.localEnd.af.capabilities.sendCommunity = true
  sendExt : s.localEnd.af.capabilities.sendExtendedCommunity = false
  always : s.localEnd.af.capabilities.allowRemoteAsOut = .always
  cisco : useOutputAttributesFor c = false

/-- The session settings an import needs. -/
structure ImpOk (c : Configuration) (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  cisco : useOutputAttributesFor c = false

theorem SessionOk.imp {c : Configuration} {s : Bgp.Session} (h : SessionOk c s) : ImpOk c s :=
  ⟨h.ebgp, h.cisco⟩

/-- What an export gives. -/
structure ExportFacts (s : Bgp.Session) (r e : Route) (a : AState) : Prop where
  net : e.network = r.network
  nh : e.nextHop = .ip s.localIp
  proto : e.protocol = .bgp
  asPath : e.asPath = #[AsSet.single s.localAs] ++ r.asPath
  bgp : e.bgp.isSome = true
  gen : e.generated = r.generated
  comms : ∀ x, x.isStandard = true → e.communities.contains x = commsOf r r.communities a x

theorem preExport_some {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.network = r.network ∧ pre.nextHop = .discard ∧ pre.communities = r.communities ∧
      pre.asPath = r.asPath ∧ pre.bgp.isSome = true ∧ (s.isEbgp = true → pre.protocol = .bgp) ∧
      pre.generated = r.generated := by
  unfold Bgp.preExport at h
  cases hb : r.bgp with
  | none => simp [hb] at h
  | some attrs =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, guard,
      Option.pure_def] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, cl, _, h⟩ := h
    simp only [Option.some.injEq] at h
    subst h
    simp [Route.communities, Route.asPath, hb]


theorem commsOf_congr {r r' : Route} (h : r.communities = r'.communities) (orig : CommunitySet)
    (a : AState) (x : Community) : commsOf r orig a x = commsOf r' orig a x := by
  cases a with
  | none => simp [commsOf, h]
  | some p => rfl

theorem export_spec {c : Configuration} {s : Bgp.Session} {r e : Route}
    {known : List (Community × Bool)} {b : Bool} {a : AState} (hs : SessionOk c s)
    (hk : Knows known r.communities) (habs : absExport c s known = some (b, a))
    (h : Bgp.exportRoute c s r = .ok (some e)) : b = true ∧ ExportFacts s r e a := by
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport s r with
  | none => simp [hpre, pure, Except.pure] at h
  | some pre =>
    obtain ⟨hn, hnh, hc, hp, hb, hpr, hg⟩ := preExport_some hpre
    simp only [hpre] at h
    unfold absExport at habs
    cases hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => simp [hpol] at habs
    | some pol =>
      simp only [hpol, Option.map_eq_some_iff] at habs h
      obtain ⟨⟨res, a'⟩, hab, heq⟩ := habs
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨o, ho, h⟩ := ok_bind_inv h
      have hctx : CtxOk (envOf c known) (Bgp.policyContext c s .out r) :=
        { cfg := rfl, uoa := hs.cisco, kind := rfl, known := hk, pfx := fun _ _ h => by cases h }
      have hO := process_abs ho hctx hb hab
      split at h
      · simp [pure, Except.pure] at h
      · rename_i hacc
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        refine ⟨by simpa [hO.acc] using hacc, ?_⟩
        have hnhip : o.output.nextHopIp? = none := by
          simp [Route.nextHopIp?, hO.nh, hnh]
        refine { net := ?_, nh := ?_, proto := ?_, asPath := ?_, bgp := ?_, gen := ?_, comms := ?_ }
        · simp [Bgp.postExport, hO.net, hn]
        · simp [Bgp.postExport, hnhip, hs.ebgp]
        · simp [Bgp.postExport, hO.proto, hpr hs.ebgp]
        · have hbo := hO.bgp
          simp only [Bgp.postExport, hs.ebgp, Route.asPath, ite_true]
          cases hob : o.output.bgp with
          | none => rw [hob] at hbo; cases hbo
          | some ob =>
            have := hO.asPath
            simp only [Route.asPath, hob, Option.map_some, Option.getD_some] at this
            have hp' : (pre.bgp.map (·.asPath)).getD #[] = (r.bgp.map (·.asPath)).getD #[] := hp
            simp [this, hp']
        · simp [Bgp.postExport]
        · simp [Bgp.postExport, hO.gen, hg]
        · intro x hx
          have hbo := hO.bgp
          simp only [Bgp.postExport, Route.communities, hs.sendComm, hs.sendExt, hs.ebgp,
            Bgp.dropNonTransitive, Option.map_some, Option.getD_some, Bool.not_true, Bool.not_false,
            ite_true, Bool.false_eq_true, ite_false]
          rw [contains_filter, contains_filter]
          have hxt : x.isTransitive = true := by cases x <;> simp_all [Community.isStandard, Community.isTransitive]
          rw [hxt, hx, Bool.true_and, Bool.true_and]
          have := hO.comms x
          rw [commsOf_congr hc] at this
          cases hob : o.output.bgp with
          | none => rw [hob] at hbo; cases hbo
          | some ob =>
            simp only [Route.communities, hob, Option.map_some, Option.getD_some] at this
            simpa [Bgp.policyContext] using this


theorem preExport_isSome {s : Bgp.Session} {r : Route} (hb : r.bgp.isSome = true)
    (he : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : r.communities.contains Bgp.noAdvertise = false)
    (hne : r.communities.contains Bgp.noExport = false) : ∃ pre, Bgp.preExport s r = some pre := by
  unfold Bgp.preExport
  cases hbr : r.bgp with
  | none => rw [hbr] at hb; cases hb
  | some attrs =>
    simp only [Route.communities, hbr, Option.map_some, Option.getD_some] at hna hne
    simp [hna, hne, he, hm, Bgp.allowAsPathOut, guard, Bgp.preExport.reflectedClusterList]

theorem export_some {c : Configuration} {s : Bgp.Session} {r : Route}
    {known : List (Community × Bool)} {a : AState} {v : Option Route} (hs : SessionOk c s)
    (hk : Knows known r.communities) (habs : absExport c s known = some (true, a))
    (hb : r.bgp.isSome = true) (hna : r.communities.contains Bgp.noAdvertise = false)
    (hne : r.communities.contains Bgp.noExport = false)
    (h : Bgp.exportRoute c s r = .ok v) : ∃ e, v = some e := by
  obtain ⟨pre, hpre⟩ := preExport_isSome hb hs.ebgp hs.always hna hne
  obtain ⟨hn, hnh, hc, hp, hbp, hpr, -⟩ := preExport_some hpre
  unfold Bgp.exportRoute at h
  simp only [hpre] at h
  unfold absExport at habs
  cases hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => simp [hpol] at habs
  | some pol =>
    simp only [hpol, Option.map_eq_some_iff] at habs h
    obtain ⟨⟨res, a'⟩, hab, heq⟩ := habs
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hv, rfl⟩ := heq
    obtain ⟨o, ho, h⟩ := ok_bind_inv h
    have hctx : CtxOk (envOf c known) (Bgp.policyContext c s .out r) :=
      { cfg := rfl, uoa := hs.cisco, kind := rfl, known := hk, pfx := fun _ _ h => by cases h }
    have hO := process_abs ho hctx hbp hab
    have : o.accepted = true := by rw [hO.acc, hv]
    simp [this, pure, Except.pure] at h
    exact ⟨_, h.symm⟩


/-- What an import gives. -/
structure ImportFacts (s : Bgp.Session) (e z : Route) (a : AState) : Prop where
  net : z.network = e.network
  nh : z.nextHop = match e.nextHopIp? with | some ip => .ip ip | none => .discard
  proto : z.protocol = .bgp
  asPath : z.asPath = e.asPath
  bgp : z.bgp.isSome = true
  gen : z.generated = e.generated
  comms : ∀ x, z.communities.contains x = commsOf e e.communities a x

theorem import_spec {c : Configuration} {s : Bgp.Session} {e z : Route}
    {known : List (Community × Bool)} {b : Bool} {a : AState} (hs : ImpOk c s)
    (hk : Knows known e.communities) {pfx : PrefixSetExpr → Option Bool}
    (hpfx : ∀ ps b, pfx ps = some b → psVal c ps e.network = b)
    (habs : absImport c s known pfx = some (b, a))
    (h : Bgp.importRoute c s e = .ok (some z)) : b = true ∧ ImportFacts s e z a := by
  unfold Bgp.importRoute at h
  cases heb : e.bgp with
  | none => simp [heb, pure, Except.pure] at h
  | some attrs =>
    simp only [heb] at h
    split at h
    · simp [pure, Except.pure] at h
    · cases hnh : e.nextHopIp? with
      | none => simp [hnh, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        simp only [hnh] at h
        unfold absImport at habs
        split at h
        · rename_i hpol
          rw [hpol] at habs
          simp only [Option.some.injEq, Prod.mk.injEq] at habs
          obtain ⟨rfl, rfl⟩ := habs
          simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          subst h
          refine ⟨rfl, ⟨rfl, by simp [hnh], by simp [hs.ebgp], ?_, rfl, rfl, ?_⟩⟩
          · simp [Route.asPath, heb]
          · intro x; simp [commsOf, Route.communities, heb]
        · rename_i pol hpol
          rw [hpol] at habs
          simp only [Option.map_eq_some_iff] at habs
          obtain ⟨⟨res, a'⟩, hab, heq⟩ := habs
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨o, ho, h⟩ := ok_bind_inv h
          have hctx : CtxOk (envOf c known pfx) (Bgp.policyContext c s .in e) :=
            { cfg := rfl, uoa := hs.cisco, kind := rfl, known := hk, pfx := hpfx }
          have hO := process_abs ho hctx rfl hab
          split at h
          · rename_i hacc
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
            subst h
            refine ⟨by rw [← hO.acc, hacc], ⟨hO.net, by rw [hO.nh]; simp [hnh], ?_, ?_, hO.bgp, hO.gen, ?_⟩⟩
            · rw [hO.proto]; simp [hs.ebgp]
            · rw [hO.asPath]; simp [Route.asPath, heb]
            · intro x
              rw [hO.comms x]
              cases a' with
              | none => simp [commsOf, Route.communities, heb]
              | some p => simp [commsOf, Bgp.policyContext]
          · simp [pure, Except.pure] at h

theorem import_some {c : Configuration} {s : Bgp.Session} {e : Route}
    {known : List (Community × Bool)} {a : AState} {v : Option Route} (hs : ImpOk c s)
    (hk : Knows known e.communities) {pfx : PrefixSetExpr → Option Bool}
    (hpfx : ∀ ps b, pfx ps = some b → psVal c ps e.network = b)
    (habs : absImport c s known pfx = some (true, a))
    (hb : e.bgp.isSome = true) (hpath : Bgp.AsPath.containsAs e.asPath s.localAs = false)
    (h : Bgp.importRoute c s e = .ok v) : ∃ z, v = some z := by
  unfold Bgp.importRoute at h
  cases heb : e.bgp with
  | none => rw [heb] at hb; cases hb
  | some attrs =>
    simp only [heb] at h
    have hp' : Bgp.AsPath.containsAs attrs.asPath s.localAs = false := by
      simpa [Route.asPath, heb] using hpath
    simp only [hp', Bool.false_eq_true, ite_false] at h
    cases hnh : e.nextHopIp? with
    | none => simp [hnh, throw, throwThe, MonadExceptOf.throw] at h
    | some nhip =>
      simp only [hnh] at h
      unfold absImport at habs
      split at h
      · simp [pure, Except.pure] at h; exact ⟨_, h.symm⟩
      · rename_i pol hpol
        rw [hpol] at habs
        simp only [Option.map_eq_some_iff] at habs
        obtain ⟨⟨res, a'⟩, hab, heq⟩ := habs
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hv, rfl⟩ := heq
        obtain ⟨o, ho, h⟩ := ok_bind_inv h
        have hctx : CtxOk (envOf c known pfx) (Bgp.policyContext c s .in e) :=
          { cfg := rfl, uoa := hs.cisco, kind := rfl, known := hk, pfx := hpfx }
        have hO := process_abs ho hctx rfl hab
        have : o.accepted = true := by rw [hO.acc, hv]
        simp [this, pure, Except.pure] at h
        exact ⟨_, h.symm⟩

end FatTreeProof
