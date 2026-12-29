import experiments.fattree.runs.trial.Pol

/-!
# Export and import of a BGP route through route maps

What `Bgp.exportRoute` and `Bgp.importRoute` do with a route when the policies are route maps
(`expRM`, `impRM` find them): the AS path, the communities, and which leaves of the route map
the route went through.
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

/-- The route map behind the peer export policy of session `s` (seen from the sender). -/
def expRM (c : Configuration) (s : Bgp.Session) : Option Statement :=
  match c.routingPolicies.find? s.localEnd.af.exportPolicy with
  | some ⟨_, ⟨[.ifThen (.conjunction ⟨[.call c1, .call c2]⟩) ⟨[.static .exitAccept]⟩ ⟨[.static .exitReject]⟩]⟩⟩ =>
    match c.routingPolicies.find? c1, c.routingPolicies.find? c2 with
    | some ⟨_, ⟨[.static .returnTrue]⟩⟩, some ⟨_, ⟨[st]⟩⟩ =>
      if rmOK c 12 st && !useOutputAttributesFor c then some st else none
    | _, _ => none
  | _ => none

/-- The route map of the import policy of session `s` (seen from the receiver). -/
def impRM (c : Configuration) (s : Bgp.Session) : Option Statement :=
  match s.localEnd.af.importPolicy with
  | some name =>
    match c.routingPolicies.find? name with
    | some ⟨_, ⟨[st]⟩⟩ => if rmOK c 12 st && !useOutputAttributesFor c then some st else none
    | _ => none
  | none => none

theorem expRM_spec {c : Configuration} {s : Bgp.Session} {st : Statement} (h : expRM c s = some st) :
    ∃ P P1 P2 c1 c2, c.routingPolicies.find? s.localEnd.af.exportPolicy = some P ∧
      P.statements = ⟨[.ifThen (.conjunction ⟨[.call c1, .call c2]⟩) ⟨[.static .exitAccept]⟩
        ⟨[.static .exitReject]⟩]⟩ ∧
      c.routingPolicies.find? c1 = some P1 ∧ P1.statements = ⟨[.static .returnTrue]⟩ ∧
      c.routingPolicies.find? c2 = some P2 ∧ P2.statements = ⟨[st]⟩ ∧ rmOK c 12 st = true ∧
      useOutputAttributesFor c = false := by
  unfold expRM at h
  split at h
  · rename_i n c1 c2 hP
    split at h
    · rename_i n1 n2 st' h1 h2
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨_, _, _, c1, c2, hP, rfl, h1, rfl, h2, rfl, hc.1, hc.2⟩
      · simp at h
    · simp at h
  · simp at h

theorem impRM_spec {c : Configuration} {s : Bgp.Session} {st : Statement} (h : impRM c s = some st) :
    ∃ name P, s.localEnd.af.importPolicy = some name ∧ c.routingPolicies.find? name = some P ∧
      P.statements = ⟨[st]⟩ ∧ rmOK c 12 st = true ∧ useOutputAttributesFor c = false := by
  unfold impRM at h
  split at h
  · rename_i name hn
    split at h
    · rename_i n st' hP
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨name, _, hn, hP, rfl, hc.1, hc.2⟩
      · simp at h
    · simp at h
  · simp at h

theorem policyContext_eq {c : Configuration} {s : Bgp.Session} {dir : Direction} {r : Route}
    (h : useOutputAttributesFor c = false) :
    Bgp.policyContext c s dir r = mkCtx c r dir (some s.forPolicy) := by
  simp [Bgp.policyContext, mkCtx, h]

/-- Communities that survive post-export on an eBGP session that sends standard communities. -/
def Kept (c : Community) : Prop := c.isStandard = true

/-- What a route map leaf did to the communities. -/
def LeafComms (sets : List Statement) (orig out : CommunitySet) : Prop :=
  ∀ c, c ∈ out.toArray ↔ c ∈ orig.toArray ∨ (sets.any isSC = true ∧ c ∈ sets.flatMap scLits)

theorem preExport_facts {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.asPath = r.asPath ∧ pre.communities = r.communities ∧ pre.network = r.network ∧
      pre.generated = r.generated ∧ pre.bgp.isSome = true ∧ pre.nextHop = .discard := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨attrs, hattrs, _, _, _, _, _, _, _, _, _, _, _, _, hpre⟩ := h
  subst hpre
  simp [Route.asPath, Route.communities, hattrs]

theorem preExport_some {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs)
    (heb : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) :
    ∃ pre, Bgp.preExport s r = some pre := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hb, heb, hm, hna, hne, Bgp.allowAsPathOut, guard]

theorem mem_filter_cs {cs : CommunitySet} {p : Community → Bool} {c : Community} :
    c ∈ (cs.filter p).toArray ↔ c ∈ cs.toArray ∧ p c = true := by
  simp [CommunitySet.filter]

theorem standard_transitive {c : Community} (h : c.isStandard = true) : Community.isTransitive c = true := by
  cases c <;> simp_all [Community.isStandard, Community.isTransitive]

/-- **Export through a route map.** -/
theorem export_facts {c : Configuration} {s : Bgp.Session} {st : Statement} (hst : expRM c s = some st)
    (heb : s.isEbgp = true) (hsc : s.localEnd.af.capabilities.sendCommunity = true)
    (hsx : s.localEnd.af.capabilities.sendExtendedCommunity = false)
    {K : BooleanExpr → Option Bool} {z x : Route}
    (hK : ∀ g v w, K g = some v → GuardV c z g w → w = v)
    (h : Bgp.exportRoute c s z = .ok (some x)) :
    ∃ sets, (true, sets) ∈ absRM K 12 st ∧ x.asPath = #[AsSet.single s.localAs] ++ z.asPath ∧
      x.network = z.network ∧ x.generated = z.generated ∧ x.bgp.isSome = true ∧
      (∀ cm, cm ∈ x.communities.toArray ↔
        (cm ∈ z.communities.toArray ∨ (sets.any isSC = true ∧ cm ∈ sets.flatMap scLits)) ∧ Kept cm) ∧
      x.nextHop = .ip s.localIp := by
  obtain ⟨P, P1, P2, c1, c2, hP, hPs, h1, hP1, h2, hP2, hok, huo⟩ := expRM_spec hst
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport s z with
  | none => simp [hpre, pure, Except.pure] at h
  | some pre =>
    simp only [hpre, hP, bind, Except.bind] at h
    cases ho : Policy.process (Bgp.policyContext c s .out z) P pre with
    | error e => rw [ho] at h; cases h
    | ok o =>
      rw [ho] at h
      simp only at h
      split at h
      · simp [pure, Except.pure] at h
      · rename_i hacc
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hacc
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        rw [policyContext_eq huo] at ho
        obtain ⟨hpa, hpc, hpn, hpg, hpb, hpnh⟩ := preExport_facts hpre
        obtain ⟨s0, r, s', hres, hs0, _, hacc', hout⟩ := process_export hPs h1 hP1 h2 hP2 hok hpb ho
        obtain ⟨⟨b, sets⟩, hmem, hval, heff⟩ := absRM_sound hK _ _ _ _ _ hres
        obtain ⟨e1, e2, e3, e4, e5, _, _, _, _, e10, e11⟩ := heff
        have hb : b = true := by simp only at hval; rw [← hval, ← hacc', hacc]
        subst hb
        rw [hs0] at e1 e2 e3 e4 e5 e11
        refine ⟨sets, hmem, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.mp (hout ▸ e4.trans hpb)
          simp only [Bgp.postExport, heb, ↓reduceIte, Route.asPath, Option.map_some, Option.getD_some, hob]
          have : o.output.asPath = z.asPath := by rw [hout, e1, hpa]
          simp only [Route.asPath, hob, Option.map_some, Option.getD_some] at this
          rw [this]
        · simp only [Bgp.postExport]; rw [hout, e2, hpn]
        · simp only [Bgp.postExport]; rw [hout, e3, hpg]
        · simp [Bgp.postExport]
        · intro cm
          obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.mp (hout ▸ e4.trans hpb)
          have hcomm : ∀ cm, cm ∈ o.output.communities.toArray ↔
              cm ∈ z.communities.toArray ∨ (sets.any isSC = true ∧ cm ∈ sets.flatMap scLits) := by
            intro cm
            cases hany : sets.any isSC
            · rw [hout, e11 hany, hpc]; simp
            · rw [hout, e10 hany cm]; simp
          simp only [Bgp.postExport, Route.communities, hob, Option.map_some, Option.getD_some, hsc, hsx,
            heb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bgp.dropNonTransitive]
          rw [mem_filter_cs, mem_filter_cs]
          have := hcomm cm
          simp only [Route.communities, hob, Option.map_some, Option.getD_some] at this
          rw [this]
          constructor
          · intro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
          · intro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, standard_transitive h2⟩
        · have : o.output.nextHop = .discard := by rw [hout, e5, hpnh]
          simp [Bgp.postExport, Route.nextHopIp?, this, heb]


/-- **Import through a route map.** -/
theorem import_facts {c : Configuration} {s : Bgp.Session} {st : Statement} (hst : impRM c s = some st)
    {K : BooleanExpr → Option Bool} {x y : Route}
    (hK : ∀ g v w, K g = some v → GuardV c x g w → w = v)
    (h : Bgp.importRoute c s x = .ok (some y)) :
    ∃ sets, (true, sets) ∈ absRM K 12 st ∧ y.asPath = x.asPath ∧
      Bgp.AsPath.containsAs x.asPath s.localAs = false ∧
      y.network = x.network ∧ y.generated = x.generated ∧ y.bgp.isSome = true ∧
      (∀ cm, cm ∈ y.communities.toArray ↔
        cm ∈ x.communities.toArray ∨ (sets.any isSC = true ∧ cm ∈ sets.flatMap scLits)) ∧
      (∀ nh, x.nextHop = .ip nh → y.nextHop = .ip nh) := by
  obtain ⟨name, P, hn, hP, hPs, hok, huo⟩ := impRM_spec hst
  unfold Bgp.importRoute at h
  cases hxb : x.bgp with
  | none => simp [hxb, pure, Except.pure] at h
  | some attrs =>
    simp only [hxb] at h
    split at h
    · simp [pure, Except.pure] at h
    · rename_i hloop
      cases hnh : x.nextHopIp? with
      | none => simp [hnh, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        simp only [hnh, hn, Option.bind_some, hP] at h
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at h
          split at h
          · rename_i hacc
            simp only [Option.some.injEq] at h
            subst h
            rw [policyContext_eq huo] at ho
            obtain ⟨s0, r, s', hres, hs0, hacc', hout⟩ := process_import hPs hok (by simp) ho
            obtain ⟨⟨b, sets⟩, hmem, hval, heff⟩ := absRM_sound hK _ _ _ _ _ hres
            obtain ⟨e1, e2, e3, e4, e5, _, _, _, _, e10, e11⟩ := heff
            have hb : b = true := by simp only at hval; rw [← hval, ← hacc', hacc]
            subst hb
            rw [hs0] at e1 e2 e3 e4 e5 e11
            refine ⟨sets, hmem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hout, e1]; simp [Route.asPath, hxb]
            · have : Bgp.AsPath.containsAs attrs.asPath s.localAs = false := by simpa using hloop
              simpa [Route.asPath, hxb] using this
            · rw [hout, e2]
            · rw [hout, e3]
            · rw [hout, e4]; rfl
            · intro cm
              cases hany : sets.any isSC
              · rw [hout, e11 hany]; simp [Route.communities, hxb]
              · rw [hout, e10 hany cm]; simp
            · intro nh hxnh
              rw [hout, e5]
              have : x.nextHopIp? = some nh := by simp [Route.nextHopIp?, hxnh]
              rw [hnh] at this; cases this; rfl
          · simp at h

/-- A route map all of whose leaves accept, as an import policy, accepts. -/
theorem import_accept {c : Configuration} {s : Bgp.Session} {st : Statement} (hst : impRM c s = some st)
    {K : BooleanExpr → Option Bool} {x : Route} {oy : Option Route}
    (hK : ∀ g v w, K g = some v → GuardV c x g w → w = v)
    (hall : ∀ l ∈ absRM K 12 st, l.1 = true)
    (hxb : x.bgp.isSome = true) (hloop : Bgp.AsPath.containsAs x.asPath s.localAs = false)
    (h : Bgp.importRoute c s x = .ok oy) : oy.isSome = true := by
  obtain ⟨name, P, hn, hP, hPs, hok, huo⟩ := impRM_spec hst
  unfold Bgp.importRoute at h
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hxb
  simp only [hattrs] at h
  have hloop' : Bgp.AsPath.containsAs attrs.asPath s.localAs = false := by
    simpa [Route.asPath, hattrs] using hloop
  simp only [hloop', Bool.false_eq_true, ↓reduceIte] at h
  cases hnh : x.nextHopIp? with
  | none => simp [hnh, throw, throwThe, MonadExceptOf.throw] at h
  | some nhip =>
    simp only [hnh, hn, Option.bind_some, hP] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i o ho
      simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [policyContext_eq huo] at ho
      obtain ⟨s0, r, s', hres, hs0, hacc', hout⟩ := process_import hPs hok (by simp) ho
      obtain ⟨⟨b, sets⟩, hmem, hval, _⟩ := absRM_sound hK _ _ _ _ _ hres
      have hb := hall _ hmem
      simp only at hb hval
      subst hb
      rw [hval] at hacc'
      rw [← h, hacc']; rfl

/-- A route map all of whose leaves accept, behind the peer export policy, accepts. -/
theorem export_accept {c : Configuration} {s : Bgp.Session} {st : Statement} (hst : expRM c s = some st)
    {K : BooleanExpr → Option Bool} {z : Route} {ox : Option Route}
    (hK : ∀ g v w, K g = some v → GuardV c z g w → w = v)
    (hall : ∀ l ∈ absRM K 12 st, l.1 = true)
    {pre : Route} (hpre : Bgp.preExport s z = some pre)
    (h : Bgp.exportRoute c s z = .ok ox) : ox.isSome = true := by
  obtain ⟨P, P1, P2, c1, c2, hP, hPs, h1, hP1, h2, hP2, hok, huo⟩ := expRM_spec hst
  unfold Bgp.exportRoute at h
  simp only [hpre, hP, bind, Except.bind] at h
  cases ho : Policy.process (Bgp.policyContext c s .out z) P pre with
  | error e => rw [ho] at h; cases h
  | ok o =>
    rw [ho] at h
    simp only at h
    rw [policyContext_eq huo] at ho
    obtain ⟨_, _, _, _, hpb, _⟩ := preExport_facts hpre
    obtain ⟨s0, r, s', hres, hs0, _, hacc', hout⟩ := process_export hPs h1 hP1 h2 hP2 hok hpb ho
    obtain ⟨⟨b, sets⟩, hmem, hval, _⟩ := absRM_sound hK _ _ _ _ _ hres
    have hb := hall _ hmem
    simp only at hb hval
    subst hb
    rw [hval] at hacc'
    simp [hacc', pure, Except.pure] at h
    rw [← h]; rfl

end FT
