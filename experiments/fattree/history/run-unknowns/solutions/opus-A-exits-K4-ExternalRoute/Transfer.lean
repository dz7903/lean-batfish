import experiments.fattree.runs.trial.Net

/-!
# Routes over one session, by the symbolic evaluation of its policies
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

theorem exportRoute_sym {c : Configuration} {s : Bgp.Session} {x y : Route} {pol : RoutingPolicy}
    {K : Know} {r : Result} {ws : List W}
    (h : Bgp.exportRoute c s x = .ok (some y))
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hK : K.config = c) (hj : useOutputAttributesFor c = false) (hkn : KnowsComms K x.communities)
    (hnp : K.noPfx = []) (hsym : symCall K policyFuel pol = some (r, ws)) :
    r.value = true ∧ ∃ pre, Bgp.preExport s x = some pre ∧
      y = Bgp.postExport s x.nextHopIp? (applyWs x ws pre) := by
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport s x with
  | none => simp [hpre, pure, Except.pure] at h
  | some pre =>
    simp only [hpre, hpol, bind, Except.bind] at h
    cases ho : Policy.process (Bgp.policyContext c s .out x) pol pre with
    | error e => simp [ho] at h
    | ok o =>
      simp only [ho] at h
      have hR : Runs K (Bgp.policyContext c s .out x) :=
        ⟨hK.symm, hj, rfl, hkn, by simp [hnp]⟩
      obtain ⟨hacc, hout⟩ := process_sym ho hR hsym
      by_cases hv : o.accepted = true
      · simp [hv, pure, Except.pure] at h
        refine ⟨by rw [← hacc]; exact hv, pre, rfl, ?_⟩
        rw [← h, hout]; rfl
      · simp [hv, pure, Except.pure] at h

theorem importRoute_sym {c : Configuration} {s : Bgp.Session} {y z : Route} {ipol : RoutingPolicy}
    {K : Know} {r : Result} {ws : List W}
    (h : Bgp.importRoute c s y = .ok (some z))
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some ipol)
    (hK : K.config = c) (hj : useOutputAttributesFor c = false) (hkn : KnowsComms K y.communities)
    (hnp : ∀ n ∈ K.noPfx, ∀ l, K.config.routeFilterLists.find? n = some l → l.permits y.network = false)
    (hsym : symCall K policyFuel ipol = some (r, ws)) :
    r.value = true ∧ ∃ attrs nhip, y.bgp = some attrs ∧ Bgp.AsPath.containsAs attrs.asPath s.localAs = false ∧
      y.nextHopIp? = some nhip ∧
      z = applyWs y ws { y with
        admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nhip,
        protocol := if s.isEbgp then .bgp else .ibgp
        bgp := some { attrs with
          receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
          originMechanism := .learned
          receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } } := by
  unfold Bgp.importRoute at h
  cases hattrs : y.bgp with
  | none => simp [hattrs, pure, Except.pure] at h
  | some attrs =>
    by_cases has : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hattrs, has, pure, Except.pure] at h
    · cases hnh : y.nextHopIp? with
      | none => simp [hattrs, has, hnh, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        simp only [hattrs, has, hnh, hpol, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i o ho
          have hR : Runs K (Bgp.policyContext c s .in y) :=
            ⟨hK.symm, hj, rfl, hkn, hnp⟩
          obtain ⟨hacc, hout⟩ := process_sym ho hR hsym
          by_cases hv : o.accepted = true
          · simp [hv, pure, Except.pure] at h
            refine ⟨by rw [← hacc]; exact hv, attrs, nhip, rfl, by simpa using has, rfl, ?_⟩
            rw [← h, hout]; rfl
          · simp [hv, pure, Except.pure] at h


/-! ## Knowledge of communities as lists -/

/-- The communities `s` agree with what `L` says. -/
def KnowsL (L : List (Community × Bool)) (s : CommunitySet) : Prop :=
  ∀ c v, (L.find? (·.1 == c)).map (·.2) = some v → s.contains c = v

theorem knows_of_entails {L L' : List (Community × Bool)} {s : CommunitySet} (he : entails L' L = true)
    (h : KnowsL L' s) : KnowsL L s := by
  intro c v hv
  obtain ⟨⟨c', v'⟩, hf, hv'⟩ := Option.map_eq_some_iff.mp hv
  simp only at hv'; subst hv'
  have hc := List.find?_some hf
  simp only [beq_iff_eq] at hc; subst hc
  have hm := List.mem_of_find?_eq_some hf
  simp only [entails, List.all_eq_true] at he
  have := he _ hm
  simp only [beq_iff_eq] at this
  exact h _ _ this

theorem find_map_snd (L : List (Community × Bool)) (f : Community → Bool → Bool) (c : Community) :
    ((L.map fun (x : Community × Bool) => (x.1, f x.1 x.2)).find? (·.1 == c)).map (·.2) =
      ((L.find? (·.1 == c)).map fun x => f x.1 x.2) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.find?_cons]
    split <;> simp_all

theorem lastComm_none_applyWs (orig : Route) :
    ∀ (ws : List W) (r : Route), lastComm ws = none → (applyWs orig ws r).communities = r.communities := by
  intro ws
  induction ws with
  | nil => intro r _; rfl
  | cons w ws ih =>
    intro r h
    cases w with
    | comm cs => simp [lastComm] at h
    | lp v =>
      simp only [lastComm] at h
      rw [applyWs, List.foldl_cons, ← applyWs, ih _ h]
      cases hb : r.bgp <;> simp [applyW, Route.modifyBgp, Route.communities, hb]
    | metric v =>
      simp only [lastComm] at h
      rw [applyWs, List.foldl_cons, ← applyWs, ih _ h]
      simp [applyW, Route.communities]

theorem lastComm_some_applyWs (orig : Route) :
    ∀ (ws : List W) (r : Route) cs, lastComm ws = some cs → r.bgp.isSome = true →
      (applyWs orig ws r).communities =
        CommunitySet.ofArray (orig.communities.toArray ++ (CommunitySet.ofArray cs).toArray) := by
  intro ws
  induction ws with
  | nil => intro r cs h; simp [lastComm] at h
  | cons w ws ih =>
    intro r cs h hb
    have hb' : (applyW orig w r).bgp.isSome = true := by
      cases w <;> cases hr : r.bgp <;> simp_all [applyW, Route.modifyBgp]
    rw [applyWs, List.foldl_cons, ← applyWs]
    cases w with
    | comm cs' =>
      simp only [lastComm] at h
      cases hl : lastComm ws with
      | none =>
        rw [hl] at h; simp at h; subst h
        rw [lastComm_none_applyWs orig ws _ hl]
        cases hr : r.bgp <;> simp_all [applyW, Route.modifyBgp, Route.communities]
      | some cs'' =>
        rw [hl] at h; simp at h; subst h
        exact ih _ _ hl hb'
    | lp v => simp only [lastComm] at h; exact ih _ _ h hb'
    | metric v => simp only [lastComm] at h; exact ih _ _ h hb'

/-- The writes of a policy whose output starts with the input's communities. -/
theorem knows_applyWs {L : List (Community × Bool)} {orig r : Route} (ws : List W)
    (hc : r.communities = orig.communities) (hb : r.bgp.isSome = true) (hk : KnowsL L orig.communities) :
    KnowsL (afterK L ws) (applyWs orig ws r).communities := by
  unfold afterK
  cases hl : lastComm ws with
  | none => rw [lastComm_none_applyWs orig ws r hl, hc]; exact hk
  | some cs =>
    rw [lastComm_some_applyWs orig ws r cs hl hb]
    intro c v hv
    rw [find_map_snd L (fun c b => b || cs.contains c) c] at hv
    obtain ⟨⟨c', v'⟩, hf, hv'⟩ := Option.map_eq_some_iff.mp hv
    have hc' := List.find?_some hf
    simp only [beq_iff_eq] at hc'; subst hc'
    simp only at hv'
    have := hk c' v' (by simp [hf])
    rw [contains_ofArray]
    simp only [Array.contains_append]
    have h2 : (CommunitySet.ofArray cs).toArray.contains c' = cs.contains c' := by
      have := contains_ofArray cs c'; simpa [CommunitySet.contains] using this
    rw [h2, ← hv']
    simp [CommunitySet.contains] at this ⊢
    rw [this]


/-! ## The shape of routes over a session -/

/-- What policies of the fragment leave alone. -/
theorem applyWs_fields (orig : Route) : ∀ (ws : List W) (r : Route),
    (applyWs orig ws r).network = r.network ∧ (applyWs orig ws r).nextHop = r.nextHop ∧
    (applyWs orig ws r).generated = r.generated ∧ (applyWs orig ws r).bgp.isSome = r.bgp.isSome ∧
    (applyWs orig ws r).asPath = r.asPath ∧ (applyWs orig ws r).nonForwarding = r.nonForwarding ∧
    (applyWs orig ws r).nonRouting = r.nonRouting := by
  intro ws
  induction ws with
  | nil => intro r; simp [applyWs]
  | cons w ws ih =>
    intro r
    rw [applyWs, List.foldl_cons, ← applyWs]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (applyW orig w r)
    rw [h1, h2, h3, h4, h5, h6, h7]
    cases w <;> cases hb : r.bgp <;> simp [applyW, Route.modifyBgp, Route.asPath, hb]

theorem preExport_fields {s : Bgp.Session} {x pre : Route} (h : Bgp.preExport s x = some pre) :
    pre.communities = x.communities ∧ pre.asPath = x.asPath ∧ pre.nextHop = .discard ∧
    pre.generated = x.generated ∧ pre.bgp.isSome = true ∧ pre.network = x.network ∧
    pre.nonForwarding = false ∧ pre.nonRouting = false := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨attrs, hattrs, _, _, _, _, _, _, _, _, _, _, cl, _, hpre⟩ := h
  subst hpre
  simp [Route.communities, Route.asPath, hattrs]

theorem contains_filter {cs : CommunitySet} {q : Community → Bool} {c : Community} (h : q c = true) :
    (cs.filter q).contains c = cs.contains c := by
  simp only [CommunitySet.filter, CommunitySet.contains]
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem, Array.mem_filter]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩

theorem postExport_fields (s : Bgp.Session) (nh : Option Ip) (r : Route) (hb : r.bgp.isSome = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = true) (he : s.isEbgp = true) :
    (Bgp.postExport s nh r).network = r.network ∧ (Bgp.postExport s nh r).generated = r.generated ∧
    (Bgp.postExport s nh r).bgp.isSome = true ∧
    (Bgp.postExport s nh r).asPath = #[AsSet.single s.localAs] ++ r.asPath ∧
    (Bgp.postExport s nh r).nonForwarding = r.nonForwarding ∧
    (Bgp.postExport s nh r).nonRouting = r.nonRouting ∧
    (∀ v, (Bgp.postExport s nh r).communities.contains (.standard v) = r.communities.contains (.standard v)) ∧
    (r.nextHopIp? = none → (Bgp.postExport s nh r).nextHop = .ip s.localIp) := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨rfl, rfl, by simp [Bgp.postExport], ?_, rfl, rfl, ?_, ?_⟩
  · simp [Bgp.postExport, Route.asPath, hattrs, he]
  · intro v
    simp only [Bgp.postExport, Route.communities, hattrs, hsc, he, Option.getD_some, Option.map_some]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bgp.dropNonTransitive]
    split
    · rw [contains_filter (by rfl), contains_filter (by rfl)]
    · rw [contains_filter (by rfl)]
  · intro hn
    simp [Bgp.postExport, hn, he]


theorem knowsComms_iff {K : Know} {s : CommunitySet} : KnowsComms K s ↔ KnowsL K.comms s := Iff.rfl

/-- The communities `Kc` speaks of are standard. -/
theorem Kc_standard (ms : List Bool) (role : Nat) : ∀ x ∈ Kc ms role, ∃ v, x.1 = .standard v := by
  intro x hx
  simp only [Kc, tenantKnow, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨t, _, rfl⟩ | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem afterK_fst (L : List (Community × Bool)) (ws : List W) :
    ∀ x ∈ afterK L ws, ∃ y ∈ L, x.1 = y.1 := by
  intro x hx
  unfold afterK at hx
  split at hx
  · exact ⟨x, hx, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, hy, rfl⟩

theorem knows_postExport {L : List (Community × Bool)} (hstd : ∀ x ∈ L, ∃ v, x.1 = .standard v)
    {s : Bgp.Session} {nh : Option Ip} {r : Route} (hb : r.bgp.isSome = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = true) (he : s.isEbgp = true)
    (hk : KnowsL L r.communities) : KnowsL L (Bgp.postExport s nh r).communities := by
  intro c v hv
  obtain ⟨⟨c', v'⟩, hf, hv'⟩ := Option.map_eq_some_iff.mp hv
  have hc := List.find?_some hf
  simp only [beq_iff_eq] at hc; subst hc
  obtain ⟨w, hw⟩ := hstd _ (List.mem_of_find?_eq_some hf)
  simp only at hw; subst hw
  rw [(postExport_fields s nh r hb hsc he).2.2.2.2.2.2.1 w]
  exact hk _ _ hv

/-- A route for `p` as a router of tier `role` may hold it. -/
structure RG (ms : List Bool) (role : Nat) (y : Route) : Prop where
  bgp : y.isBgpRoute = true
  comms : KnowsL (Kc ms role) y.communities
  as : ∀ seg ∈ y.asPath, ∀ a ∈ seg.asns, asOk role a = true
  nr : y.nonRouting = false


theorem importB_fields (y : Route) (attrs : BgpAttrs) (hattrs : y.bgp = some attrs) (s : Bgp.Session)
    (nhip : Ip) :
    let b : Route := { y with
      admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nhip,
      protocol := if s.isEbgp then .bgp else .ibgp
      bgp := some { attrs with
        receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
        originMechanism := .learned
        receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }
    b.communities = y.communities ∧ b.asPath = y.asPath ∧ b.generated = y.generated ∧
      b.bgp.isSome = true ∧ b.nonRouting = y.nonRouting := by
  simp [Route.communities, Route.asPath, hattrs]

theorem getElem!_of_getElem? {a : Array Router} {k : Nat} {r : Router} (h : a[k]? = some r) :
    a[k]! = r := by
  simp [getElem!_def, h]

/-- **Safety over one session**: a route for `p` of the sender's tier, exported and imported,
is a route of the receiver's tier. -/
theorem sess_safe {ms : List Bool} {i : Nat} {l : BgpLink} {kr ir : Router}
    (hk : N.routers[l.sender]? = some kr) (hi : N.routers[i]? = some ir)
    (hchk : sessCheck ms i l = true)
    (hjk : useOutputAttributesFor kr.config = false) (hji : useOutputAttributesFor ir.config = false)
    (hsc : l.session.reverse.localEnd.af.capabilities.sendCommunity = true)
    (he : l.session.reverse.isEbgp = true)
    {x y z : Route} (hx : RG ms (roleOf l.sender) x)
    (hexp : Bgp.exportRoute kr.config l.session.reverse x = .ok (some y))
    (himp : Bgp.importRoute ir.config l.session y = .ok (some z)) : RG ms (roleOf i) z := by
  unfold sessCheck at hchk
  simp only [getElem!_of_getElem? hk, getElem!_of_getElem? hi] at hchk
  cases hpol : kr.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
  | none => simp [hpol] at hchk
  | some pol =>
    simp only [hpol] at hchk
    cases hs : symCall ⟨kr.config, Kc ms (roleOf l.sender), []⟩ policyFuel pol with
    | none => simp [hs] at hchk
    | some rw1 =>
      obtain ⟨r, ws⟩ := rw1
      simp only [hs] at hchk
      obtain ⟨hv, pre, hpre, rfl⟩ := exportRoute_sym (K := ⟨kr.config, Kc ms (roleOf l.sender), []⟩) hexp hpol rfl hjk hx.comms rfl hs
      simp only [hv, Bool.not_true, Bool.false_or] at hchk
      cases hipol : l.session.localEnd.af.importPolicy.bind ir.config.routingPolicies.find? with
      | none => simp [hipol] at hchk
      | some ipol =>
        simp only [hipol] at hchk
        cases hs2 : symCall ⟨ir.config, afterK (Kc ms (roleOf l.sender)) ws, []⟩ policyFuel ipol with
        | none => simp [hs2] at hchk
        | some rw2 =>
          obtain ⟨r2, ws2⟩ := rw2
          simp only [hs2] at hchk
          obtain ⟨hpc, hpa, hpn, hpg, hpb, _, _, hpr⟩ := preExport_fields hpre
          obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := applyWs_fields x ws pre
          have hb1 : (applyWs x ws pre).bgp.isSome = true := by rw [f4, hpb]
          obtain ⟨g1, g2, g3, g4, g5, g6r, g6, g7⟩ := postExport_fields l.session.reverse x.nextHopIp? _ hb1 hsc he
          have hky : KnowsL (afterK (Kc ms (roleOf l.sender)) ws)
              (Bgp.postExport l.session.reverse x.nextHopIp? (applyWs x ws pre)).communities :=
            knows_postExport (fun a ha => by
                obtain ⟨b, hb, hab⟩ := afterK_fst _ _ a ha
                obtain ⟨v, hv⟩ := Kc_standard ms _ b hb
                exact ⟨v, hab.trans hv⟩) hb1 hsc he
              (knows_applyWs ws hpc hpb hx.comms)
          obtain ⟨hv2, attrs, nhip, hattrs, _, _, hz⟩ := importRoute_sym
            (K := ⟨ir.config, afterK (Kc ms (roleOf l.sender)) ws, []⟩) himp hipol rfl hji hky
            (by simp) hs2
          obtain ⟨hbc, hbp, hbg, hbb, hbr⟩ := importB_fields _ attrs hattrs l.session nhip
          rw [hz]
          simp only [hv2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hchk
          obtain ⟨hent, hstep⟩ := hchk
          obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := applyWs_fields (Bgp.postExport l.session.reverse x.nextHopIp? (applyWs x ws pre)) ws2 _
          refine ⟨?_, ?_, ?_, by rw [k7, hbr, g6r, f7, hpr]⟩
          · have hx1 := hx.bgp
            simp only [Route.isBgpRoute, Bool.and_eq_true, Bool.not_eq_true'] at hx1 ⊢
            exact ⟨by rw [k4]; exact hbb, by rw [k3, hbg, g2, f3, hpg]; exact hx1.2⟩
          · exact knows_of_entails hent (knows_applyWs ws2 hbc hbb hky)
          · intro seg hseg a ha
            rw [k5] at hseg
            rw [hbp, g4, f5, hpa] at hseg
            simp only [asStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hstep
            rcases hstep with ⟨⟨hk2, hi1⟩, hcore⟩ | hi0
            · rw [hi1]
              rcases Array.mem_append.mp hseg with hs1 | hs1
              · have h1 : seg = AsSet.single l.session.reverse.localAs := by simpa using hs1
                subst h1
                have h2 : a = l.session.reverse.localAs := by simpa [AsSet.single] using ha
                subst h2
                simp [asOk]; right; simpa using hcore
              · have := hx.as seg hs1 a ha
                rw [hk2] at this
                simp only [asOk, ↓reduceIte, decide_eq_true_eq] at this
                simp [asOk, this]
            · rw [hi0]; simp [asOk]


/-! ## Routes that get through -/

theorem preExport_some {s : Bgp.Session} {x : Route} {attrs : BgpAttrs} (hb : x.bgp = some attrs)
    (he : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) : ∃ pre, Bgp.preExport s x = some pre := by
  simp [Bgp.preExport, hb, he, hm, hna, hne, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList, guard,
    Option.bind]

theorem exportRoute_accept {c : Configuration} {s : Bgp.Session} {x : Route} {pre : Route}
    {pol : RoutingPolicy} {K : Know} {r : Result} {ws : List W}
    (hok : ∃ o, Bgp.exportRoute c s x = .ok o) (hpre : Bgp.preExport s x = some pre)
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hK : K.config = c) (hj : useOutputAttributesFor c = false) (hkn : KnowsComms K x.communities)
    (hnp : K.noPfx = []) (hsym : symCall K policyFuel pol = some (r, ws)) (hv : r.value = true) :
    Bgp.exportRoute c s x = .ok (some (Bgp.postExport s x.nextHopIp? (applyWs x ws pre))) := by
  obtain ⟨o, ho⟩ := hok
  cases o with
  | some y =>
    obtain ⟨_, pre', hpre', rfl⟩ := exportRoute_sym ho hpol hK hj hkn hnp hsym
    rw [hpre] at hpre'; cases hpre'; exact ho
  | none =>
    exfalso
    unfold Bgp.exportRoute at ho
    simp only [hpre, hpol, bind, Except.bind] at ho
    cases hp : Policy.process (Bgp.policyContext c s .out x) pol pre with
    | error e => simp [hp] at ho
    | ok out =>
      simp only [hp] at ho
      have hR : Runs K (Bgp.policyContext c s .out x) := ⟨hK.symm, hj, rfl, hkn, by simp [hnp]⟩
      obtain ⟨hacc, _⟩ := process_sym hp hR hsym
      rw [hv] at hacc
      simp [hacc, pure, Except.pure] at ho

theorem importRoute_accept {c : Configuration} {s : Bgp.Session} {y : Route} {ipol : RoutingPolicy}
    {K : Know} {r : Result} {ws : List W} {attrs : BgpAttrs} {nhip : Ip}
    (hok : ∃ o, Bgp.importRoute c s y = .ok o) (hb : y.bgp = some attrs)
    (has : Bgp.AsPath.containsAs attrs.asPath s.localAs = false) (hnh : y.nextHopIp? = some nhip)
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some ipol)
    (hK : K.config = c) (hj : useOutputAttributesFor c = false) (hkn : KnowsComms K y.communities)
    (hnp : ∀ n ∈ K.noPfx, ∀ l, K.config.routeFilterLists.find? n = some l → l.permits y.network = false)
    (hsym : symCall K policyFuel ipol = some (r, ws)) (hv : r.value = true) :
    ∃ z, Bgp.importRoute c s y = .ok (some z) := by
  obtain ⟨o, ho⟩ := hok
  cases o with
  | some z => exact ⟨z, ho⟩
  | none =>
    exfalso
    unfold Bgp.importRoute at ho
    simp only [hb, has, hnh, hpol, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at ho
    split at ho
    · cases ho
    · rename_i out hp
      have hR : Runs K (Bgp.policyContext c s .in y) := ⟨hK.symm, hj, rfl, hkn, hnp⟩
      obtain ⟨hacc, _⟩ := process_sym hp hR hsym
      rw [hv] at hacc
      simp [hacc, pure, Except.pure] at ho

end FatTreeProof
