import experiments.fattree.runs.trial.Net

/-!
# Routes for `p` stay good from router to router
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company Company.Abs

/-- The WAN part of an AS path: in order and of class `t` only. -/
def WOk (t : Nat) (asns : List Nat) : Prop :=
  (∀ b ∈ asns, 0 < b ∧ b < 4200000000) ∧
  ∀ u, 1 ≤ u → u ≤ 4 →
    (regexFind (classRegex u) (AsPath.render (((64500 :: asns).map AsSet.single).toArray)) = .ok true ↔ u = t)

/-- A good route for `p`. -/
def Good (p : Prefix) (t s : Nat) (r : Route) : Prop :=
  r.network = p ∧ r.protocol = .bgp ∧ r.nonRouting = false ∧ r.generated = false ∧ r.bgp.isSome ∧
  (∃ Ns asns, (∀ a ∈ Ns, a ∈ netAsns) ∧ WOk t asns ∧
    r.asPath = ((Ns ++ 64500 :: asns).map AsSet.single).toArray) ∧
  r.communities.contains externalTag = true ∧
  (∀ u, 1 ≤ u → u ≤ 3 → (r.communities.contains (serviceTag u) = true ↔ u = s)) ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false

theorem filter_contains (cs : CommunitySet) (q : Community → Bool) (x : Community) :
    (cs.filter q).contains x = (cs.contains x && q x) := by
  simp only [CommunitySet.filter, CommunitySet.contains]
  cases h : q x
  · simp only [Bool.and_false]
    cases hc : (cs.toArray.filter q).contains x
    · rfl
    · have := Array.contains_iff_mem.mp hc
      simp [Array.mem_filter, h] at this
  · simp only [Bool.and_true]
    rw [Bool.eq_iff_iff]
    simp [Array.contains_iff_mem, Array.mem_filter, h]

theorem std_standard (x : Community) (h : x = downTag ∨ x = externalTag ∨ isSvc x = true ∨ x = Bgp.noExport ∨ x = Bgp.noAdvertise) :
    x.isStandard = true ∧ x.isTransitive = true := by
  rcases h with rfl | rfl | h | rfl | rfl
  · decide
  · decide
  · simp only [isSvc, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl <;> decide
  · decide
  · decide

/-- Post-export keeps the standard communities. -/
theorem postExport_contains (s : Bgp.Session) (hs : s.localEnd.af.capabilities.sendCommunity = true)
    (nh : Option Ip) (o : Route) (x : Community) (hx : x.isStandard = true ∧ x.isTransitive = true) :
    (Bgp.postExport s nh o).communities.contains x = o.communities.contains x := by
  simp only [Bgp.postExport, Route.communities, Option.map_some, Option.getD_some, hs, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  cases hb : o.bgp with
  | none =>
    simp only [Option.getD_none]
    split <;> split <;> rfl
  | some b =>
    simp only [Option.getD_some, Option.map_some]
    split <;> split <;> simp only [Bgp.dropNonTransitive, filter_contains, hx.1, hx.2, Bool.and_true]

theorem routerSafe_of (j : Fin network.size) : routerSafe network.routers[j] = true := by
  have := routers_safe
  simp only [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

structure LinkFacts (j : Fin network.size) (l : BgpLink) : Prop where
  safe : linkSafe network.routers[j].config l = true
  dir : linkDir network.routers[j].config j.val l = true
  tierS : asTier l.session.reverse.localAs = tierOf l.sender
  tierR : asTier l.session.localAs = tierOf j.val
  always : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  so : sessionOk l.session = true
  sor : sessionOk l.session.reverse = true
  asn : netAsns.contains l.session.reverse.localAs = true
  kc : ∀ k, network.routers[l.sender]? = some k → configOk k.config = true
  jc : configOk network.routers[j].config = true

theorem link_facts (j : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[j].bgpLinks) : LinkFacts j l := by
  have h := routerSafe_of j
  simp only [routerSafe, Bool.and_eq_true, Array.all_eq_true', beq_iff_eq] at h
  obtain ⟨hjc, h2⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f'⟩, g⟩, h'⟩, i'⟩ := h2 l hl
  rw [index_eq] at b d
  refine ⟨a, b, c, d, e, f', g, h', ?_, hjc⟩
  intro k hk
  rw [hk] at i'
  exact i'

/-- The environment of a good route is sound for the policy contexts of its transfers. -/
theorem snd_of_good {p : Prefix} {t s : Nat} {r : Route} (hr : Good p t s r) (c : Configuration)
    (hc : configOk c = true) (ses : Bgp.Session) (dir : Policy.Direction) :
    Snd c (envC (r.communities.contains downTag) true s (fun _ => none) (fun _ => none))
      (Bgp.policyContext c ses dir r) := by
  obtain ⟨_, hproto, _, _, _, _, hext, hsvc, _, _⟩ := hr
  simp only [configOk, Bool.and_eq_true, Bool.not_eq_true'] at hc
  refine ⟨rfl, hc.1, rfl, ?_, by simp [envC], by simp [envC], by simp [Bgp.policyContext, envC, hproto]⟩
  intro x b hx
  simp only [envC] at hx
  simp only [Bgp.policyContext]
  split at hx
  · rename_i h; simp only [beq_iff_eq] at h; subst h; simpa using hx
  · split at hx
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx; exact hext
    · split at hx
      · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
        have := hsvc 1 (by omega) (by omega)
        cases hb : r.communities.contains (serviceTag 1) <;> simp_all <;> omega
      · split at hx
        · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
          have := hsvc 2 (by omega) (by omega)
          cases hb : r.communities.contains (serviceTag 2) <;> simp_all <;> omega
        · split at hx
          · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
            have := hsvc 3 (by omega) (by omega)
            cases hb : r.communities.contains (serviceTag 3) <;> simp_all <;> omega
          · cases hx

theorem preExport_fields {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.network = r.network ∧ pre.protocol = (if s.isEbgp then .bgp else .ibgp) ∧ pre.nonRouting = false ∧
      pre.generated = r.generated ∧ pre.asPath = r.asPath ∧ pre.communities = r.communities ∧
      pre.bgp.isSome = true := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨a, hb, _, _, _, _, _, _, _, _, _, _, _, _, hpre⟩ := h
  simp only [Option.some.injEq] at hpre
  subst hpre
  simp [Route.asPath, Route.communities, hb]

/-- Edits whose communities carry no service keep a route good. -/
theorem good_edits {p : Prefix} {t s : Nat} {r o : Route} (hr : Good p t s r) (es : List Edit)
    (hsafe : safeEdits es = true) (hnet : o.network = p) (hproto : o.protocol = .bgp)
    (hnr : o.nonRouting = false) (hgen : o.generated = false) (hb : o.bgp.isSome = true)
    (hpath : o.asPath = r.asPath) (hcomm : o.communities = r.communities) :
    Good p t s (applyEdits r es o) := by
  obtain ⟨_, _, _, _, _, hpathr, hext, hsvc, hnoe, hnoa⟩ := hr
  have hf := applyEdits_fields r es o
  have hc := applyEdits_comms r es o hb
  refine ⟨by rw [hf.1, hnet], by rw [hf.2.2.1, hproto], by rw [hf.2.2.2.1, hnr],
    by rw [hf.2.2.2.2.2.1, hgen], by rw [hf.2.2.2.2.2.2.2.2, hb], by rw [hf.2.2.2.2.2.2.2.1, hpath]; exact hpathr,
    ?_, ?_, ?_, ?_⟩
  · rw [hc]; split
    · rw [mem_unionComms, hext]; rfl
    · rw [hcomm]; exact hext
  · intro u hu1 hu3
    rw [hc]; split
    · rename_i L hL
      rw [mem_unionComms]
      have hL' : L.contains (serviceTag u) = false := by
        simp only [safeEdits, hL, Bool.not_eq_true'] at hsafe
        cases hcu : L.contains (serviceTag u)
        · rfl
        · have hm := Array.contains_iff_mem.mp hcu
          have : L.any isBad = true := Array.any_eq_true'.mpr ⟨_, hm, by
            simp only [isBad, isSvc, Bool.or_eq_true, beq_iff_eq]
            rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl <;> simp⟩
          rw [this] at hsafe; cases hsafe
      rw [hL', Bool.or_false]; exact hsvc u hu1 hu3
    · rw [hcomm]; exact hsvc u hu1 hu3
  · rw [hc]; split
    · rename_i L hL
      rw [mem_unionComms, hnoe, Bool.false_or]
      simp only [safeEdits, hL, Bool.not_eq_true'] at hsafe
      cases hcu : L.contains Bgp.noExport
      · rfl
      · have : L.any isBad = true := Array.any_eq_true'.mpr ⟨_, Array.contains_iff_mem.mp hcu, by simp [isBad]⟩
        rw [this] at hsafe; cases hsafe
    · rw [hcomm]; exact hnoe
  · rw [hc]; split
    · rename_i L hL
      rw [mem_unionComms, hnoa, Bool.false_or]
      simp only [safeEdits, hL, Bool.not_eq_true'] at hsafe
      cases hcu : L.contains Bgp.noAdvertise
      · rfl
      · have : L.any isBad = true := Array.any_eq_true'.mpr ⟨_, Array.contains_iff_mem.mp hcu, by simp [isBad]⟩
        rw [this] at hsafe; cases hsafe
    · rw [hcomm]; exact hnoa

theorem postExport_fields (ses : Bgp.Session) (nh : Option Ip) (o : Route) (hb : o.bgp.isSome = true)
    (heb : ses.isEbgp = true) (hproto : o.protocol = .bgp) :
    (Bgp.postExport ses nh o).network = o.network ∧ (Bgp.postExport ses nh o).protocol = .bgp ∧
    (Bgp.postExport ses nh o).nonRouting = o.nonRouting ∧ (Bgp.postExport ses nh o).generated = o.generated ∧
    (Bgp.postExport ses nh o).bgp.isSome = true ∧
    (Bgp.postExport ses nh o).asPath = #[AsSet.single ses.localAs] ++ o.asPath := by
  cases h : o.bgp with
  | none => simp [h] at hb
  | some b =>
    refine ⟨rfl, by simp [Bgp.postExport, hproto], rfl, rfl, by simp [Bgp.postExport], ?_⟩
    simp [Bgp.postExport, heb, Route.asPath, h]

theorem path_cons (a : Nat) (Ns asns : List Nat) :
    #[AsSet.single a] ++ ((Ns ++ 64500 :: asns).map AsSet.single).toArray =
      (((a :: Ns) ++ 64500 :: asns).map AsSet.single).toArray := by
  simp

/-- **Transfer**: a good route, exported over a link and imported, is good. -/
theorem transfer_good {p : Prefix} {t s : Nat} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (j : Fin network.size)
    (l : BgpLink) (hl : l ∈ network.routers[j].bgpLinks) (k : Router) (hk : network.routers[l.sender]? = some k)
    {r e z : Route} (hr : Good p t s r)
    (he : Bgp.exportRoute k.config l.session.reverse r = .ok (some e))
    (hz : Bgp.importRoute network.routers[j].config l.session e = .ok (some z)) :
    Good p t s z ∧ z.asPath = #[AsSet.single l.session.reverse.localAs] ++ r.asPath ∧
    ∃ pol outs es, k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy = some pol ∧
      outcomes k.config (envC (r.communities.contains downTag) true s (fun _ => none) (fun _ => none)) pol = some outs ∧
      (true, es) ∈ outs ∧
      ((l.session.localEnd.af.importPolicy.bind network.routers[j].config.routingPolicies.find? = none ∧
          z.communities.contains downTag = downAfter (r.communities.contains downTag) es) ∨
       (∃ pol' outs' es', l.session.localEnd.af.importPolicy.bind network.routers[j].config.routingPolicies.find? = some pol' ∧
          outcomes network.routers[j].config (envC (downAfter (r.communities.contains downTag) es) true s (fun _ => none) (fun _ => none)) pol' = some outs' ∧
          (true, es') ∈ outs' ∧
          z.communities.contains downTag = downAfter (downAfter (r.communities.contains downTag) es) es')) := by
  have lf := link_facts j l hl
  have hls := lf.safe
  have hso := lf.so
  have hsor := lf.sor
  have hasn := lf.asn
  have hkc := lf.kc k hk
  have hcfgj := lf.jc
  obtain ⟨pre, pol, o, hpre, hpol, hproc, hacc, rfl⟩ := exportRoute_some he
  have hsor' := hsor
  simp only [sessionOk, Bool.and_eq_true, Bool.not_eq_true'] at hsor'
  obtain ⟨⟨⟨heb, hsc⟩, _⟩, _⟩ := hsor'
  have hso' := hso
  simp only [sessionOk, Bool.and_eq_true, Bool.not_eq_true'] at hso'
  obtain ⟨⟨⟨heb', _⟩, _⟩, _⟩ := hso'
  -- The export policy.
  obtain ⟨down, hdown⟩ : ∃ d, d = r.communities.contains downTag := ⟨_, rfl⟩
  simp only [linkSafe, List.all_eq_true] at hls
  have hls' := hls down (by cases down <;> simp) s (by
    rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl <;> simp)
  rw [hk] at hls'
  simp only [hpol] at hls'
  cases ho : outcomes k.config (envC down true s (fun _ => none) (fun _ => none)) pol with
  | none => rw [ho] at hls'; cases hls'
  | some outs =>
    rw [ho] at hls'
    simp only [List.all_eq_true] at hls'
    obtain ⟨es, hmem, hout⟩ := process_sound k.config _ _ (hdown ▸ snd_of_good hr k.config hkc _ _) pol pre outs ho o hproc
    have := hls' _ hmem
    simp only [hacc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    obtain ⟨hse, himp⟩ := this
    obtain ⟨hpn, hpp, hpnr, hpg, hpa, hpc, hpb⟩ := preExport_fields hpre
    simp only [heb, ↓reduceIte] at hpp
    have hog : Good p t s o.output := by
      rw [hout]
      exact good_edits hr es hse (by rw [hpn]; exact hr.1) hpp hpnr (by rw [hpg]; exact hr.2.2.2.1) hpb hpa hpc
    -- The exported route.
    have hob := hog.2.2.2.2.1
    obtain ⟨pf1, pf2, pf3, pf4, pf5, pf6⟩ := postExport_fields l.session.reverse r.nextHopIp? o.output hob heb hog.2.1
    have heg : Good p t s (Bgp.postExport l.session.reverse r.nextHopIp? o.output) := by
      obtain ⟨g1, _, g3, g4, _, ⟨Ns, asns, hNs, hW, hpath⟩, g7, g8, g9, g10⟩ := hog
      refine ⟨by rw [pf1, g1], pf2, by rw [pf3, g3], by rw [pf4, g4], pf5,
        ⟨l.session.reverse.localAs :: Ns, asns, ?_, hW, by rw [pf6, hpath, path_cons]⟩, ?_, ?_,
        by rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact g9,
        by rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; exact g10⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.contains_iff_mem.mp hasn
        · exact hNs a ha
      · rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inr (Or.inl rfl)))]; exact g7
      · intro u hu1 hu3
        rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inr (Or.inr (by
          simp only [isSvc, Bool.or_eq_true, beq_iff_eq]
          rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl <;> simp))))]
        exact g8 u hu1 hu3
    -- The import.
    obtain ⟨attrs, nhip, hb', _, himpc⟩ := importRoute_some hz
    have hbase : ∀ (ib : Route), ib = importBase l.session (Bgp.postExport l.session.reverse r.nextHopIp? o.output) attrs nhip →
        ib.network = p ∧ ib.protocol = .bgp ∧ ib.nonRouting = false ∧ ib.generated = false ∧ ib.bgp.isSome = true ∧
        ib.asPath = (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath ∧
        ib.communities = (Bgp.postExport l.session.reverse r.nextHopIp? o.output).communities := by
      intro ib hib; subst hib
      refine ⟨heg.1, by simp [importBase, heb'], heg.2.2.1, heg.2.2.2.1, by simp [importBase], ?_, ?_⟩
      · simp [importBase, Route.asPath, hb']
      · simp [importBase, Route.communities, hb']
    have hdown' : downAfter down es =
        (Bgp.postExport l.session.reverse r.nextHopIp? o.output).communities.contains downTag := by
      rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inl rfl)), hout]
      show downAfter down es = (applyEdits r es pre).communities.contains downTag
      rw [applyEdits_comms r es pre hpb, hpc]
      unfold downAfter
      cases hlc : lastComms es with
      | some L => simp only [mem_unionComms, hdown]
      | none => simp only [hdown]
    have hepath : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath =
        #[AsSet.single l.session.reverse.localAs] ++ r.asPath := by
      rw [pf6, hout]; simp only [Bgp.policyContext]
      rw [(applyEdits_fields r es pre).2.2.2.2.2.2.2.1, hpa]
    have hmem1 : (true, es) ∈ outs := by rw [← hacc]; exact hmem
    subst hdown
    rcases himpc with ⟨hnone, rfl⟩ | ⟨pol', o', hpol', hproc', hacc', rfl⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbase _ rfl
      have := good_edits heg [] rfl b1 b2 b3 b4 b5 b6 b7
      refine ⟨by simpa [applyEdits] using this, by rw [b6, hepath], pol, outs, es, hpol, ho, hmem1,
        Or.inl ⟨hnone, by rw [b7, ← hdown']⟩⟩
    · simp only [importSafe, hpol'] at himp
      rw [hdown'] at himp
      cases ho' : outcomes network.routers[j].config (envC ((Bgp.postExport l.session.reverse r.nextHopIp? o.output).communities.contains downTag) true s (fun _ => none) (fun _ => none)) pol' with
      | none => rw [ho'] at himp; cases himp
      | some outs' =>
        rw [ho'] at himp
        simp only [List.all_eq_true] at himp
        obtain ⟨es', hmem', hout'⟩ := process_sound _ _ _ (snd_of_good heg _ hcfgj _ _) pol' _ outs' ho' o' hproc'
        simp only [Bgp.policyContext] at hout'
        have := himp _ hmem'
        simp only [hacc', Bool.not_true, Bool.false_or] at this
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbase _ rfl
        have hmem2 : (true, es') ∈ outs' := by rw [← hacc']; exact hmem'
        have hge := good_edits heg es' this b1 b2 b3 b4 b5 b6 b7
        rw [← hout'] at hge
        refine ⟨hge, ?_, pol, outs, es, hpol, ho, hmem1, Or.inr ⟨pol', outs', es', hpol', ?_, hmem2, ?_⟩⟩
        · rw [hout', (applyEdits_fields _ es' _).2.2.2.2.2.2.2.1, b6, hepath]
        · rw [hdown']; exact ho'
        · rw [hout', applyEdits_comms _ es' _ b5]
          rw [hdown']
          unfold downAfter
          cases hlc : lastComms es' with
          | some L => simp only [mem_unionComms]
          | none => simp only [b7]

/-! ## Routes from the WAN -/

def wanEdits (es : List Edit) : Bool :=
  match lastComms es with
  | some L => L.contains externalTag && !L.any isBad
  | none => false

def wanOk (r : Router) : Bool :=
  configOk r.config && r.externalPeers.all fun (_, ses) =>
    ses.isEbgp &&
    match ses.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | none => false
    | some pol => [1, 2, 3].all fun s =>
      match outcomes r.config (envC false false s (fun _ => none) (fun _ => none)) pol with
      | none => false
      | some outs => outs.all fun (acc, es) => !acc || wanEdits es

theorem routers_wan : network.routers.all wanOk = true := by native_decide

theorem wanOk_of (j : Fin network.size) : wanOk network.routers[j] = true := by
  have := routers_wan
  simp only [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

/-- **Routes from the WAN**: an announcement of `p` in order, once imported, is good. -/
theorem wan_good {p : Prefix} {t s : Nat} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (j : Fin network.size)
    (e : Ip × Bgp.Session) (he : e ∈ network.routers[j].externalPeers)
    (ip : Ip) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType)
    (hord : InOrder t s (announcement ip p asPath comms med origin)) {z : Route}
    (hz : Bgp.importRoute network.routers[j].config e.2 (announcement ip p asPath comms med origin) = .ok (some z)) :
    Good p t s z := by
  have hw := wanOk_of j
  simp only [wanOk, Bool.and_eq_true, Array.all_eq_true'] at hw
  obtain ⟨hcfg, hpeers⟩ := hw
  have hpe := hpeers e he
  obtain ⟨eip, ses⟩ := e
  obtain ⟨hclass, hsvc, ⟨asns, hpath, hasns⟩, hdn, hext, hne, hna⟩ := hord
  obtain ⟨attrs, nhip, hb, _, himpc⟩ := importRoute_some hz
  simp only [Bool.and_eq_true] at hpe
  obtain ⟨heb, hpe⟩ := hpe
  rcases himpc with ⟨hnone, _⟩ | ⟨pol, o, hpol, hproc, hacc, rfl⟩
  · rw [hnone] at hpe; cases hpe
  · rw [hpol] at hpe
    simp only [List.all_eq_true] at hpe
    have hpe' := hpe s (by rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl <;> simp)
    let a := announcement ip p asPath comms med origin
    have hsnd : Snd network.routers[j].config (envC false false s (fun _ => none) (fun _ => none))
        (Bgp.policyContext network.routers[j].config ses .in a) := by
      simp only [configOk, Bool.and_eq_true, Bool.not_eq_true'] at hcfg
      refine ⟨rfl, hcfg.1, rfl, ?_, by simp [envC], by simp [envC], by simp [Bgp.policyContext, envC, a, announcement]⟩
      intro x b hx
      simp only [envC] at hx
      simp only [Bgp.policyContext]
      have hcm : a.communities = communitiesOf a := rfl
      split at hx
      · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
        rw [hcm]; exact hdn
      · split at hx
        · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
          rw [hcm]; exact hext
        · have hsv : ∀ u, 1 ≤ u → u ≤ 3 → a.communities.contains (serviceTag u) = (u == s) := by
            intro u hu1 hu3
            have := hsvc u hu1 hu3
            rw [hcm]
            exact Bool.eq_iff_iff.mpr (this.trans beq_iff_eq.symm)
          split at hx
          · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
            rw [hsv 1 (by omega) (by omega), Bool.beq_comm]
          · split at hx
            · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
              rw [hsv 2 (by omega) (by omega), Bool.beq_comm]
            · split at hx
              · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
                rw [hsv 3 (by omega) (by omega), Bool.beq_comm]
              · cases hx
    cases ho : outcomes network.routers[j].config (envC false false s (fun _ => none) (fun _ => none)) pol with
    | none => rw [ho] at hpe'; cases hpe'
    | some outs =>
      rw [ho] at hpe'
      simp only [List.all_eq_true] at hpe'
      obtain ⟨es, hmem, hout⟩ := process_sound _ _ _ hsnd pol _ outs ho o hproc
      have hwe := hpe' _ hmem
      simp only [hacc, Bool.not_true, Bool.false_or] at hwe
      rw [hout]
      simp only [Bgp.policyContext]
      have hib : (importBase ses a attrs nhip).bgp.isSome = true := by simp [importBase]
      have hf := applyEdits_fields a es (importBase ses a attrs nhip)
      have hc := applyEdits_comms a es (importBase ses a attrs nhip) hib
      unfold wanEdits at hwe
      cases hlc : lastComms es with
      | none => rw [hlc] at hwe; cases hwe
      | some L =>
        rw [hlc] at hwe hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwe
        refine ⟨by rw [hf.1]; rfl, by rw [hf.2.2.1]; simp [importBase, heb], by rw [hf.2.2.2.1]; rfl,
          by rw [hf.2.2.2.2.2.1]; rfl, by rw [hf.2.2.2.2.2.2.2.2]; exact hib,
          ⟨[], asns, by simp, ⟨hasns, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
        · intro u hu1 hu3
          have := hclass u hu1 hu3
          simp only [InClass, Route.asPath, a, announcement, Option.map_some, Option.getD_some] at this
          have hpath' : asPath = ((64500 :: asns).map AsSet.single).toArray := by
            simpa [Route.asPath, announcement] using hpath
          rw [hpath'] at this
          exact this
        · rw [hf.2.2.2.2.2.2.2.1]
          simp [importBase, Route.asPath, hb]
          have : attrs.asPath = asPath := by
            simp only [a, announcement, Option.some.injEq] at hb; rw [← hb]
          rw [this]; simpa [Route.asPath, announcement] using hpath
        · rw [hc, mem_unionComms, hwe.1, Bool.or_true]
        · intro u hu1 hu3
          rw [hc, mem_unionComms]
          have hL : L.contains (serviceTag u) = false := by
            cases hcu : L.contains (serviceTag u)
            · rfl
            · have hm := Array.contains_iff_mem.mp hcu
              have : L.any isBad = true := Array.any_eq_true'.mpr ⟨_, hm, by
                simp only [isBad, isSvc, Bool.or_eq_true, beq_iff_eq]
                rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl <;> simp⟩
              rw [this] at hwe; cases hwe.2
          rw [hL, Bool.or_false]
          exact hsvc u hu1 hu3
        · rw [hc, mem_unionComms]
          have : L.contains Bgp.noExport = false := by
            cases hcu : L.contains Bgp.noExport
            · rfl
            · have : L.any isBad = true := Array.any_eq_true'.mpr ⟨_, Array.contains_iff_mem.mp hcu, by simp [isBad]⟩
              rw [this] at hwe; cases hwe.2
          rw [this, Bool.or_false]; exact hne
        · rw [hc, mem_unionComms]
          have : L.contains Bgp.noAdvertise = false := by
            cases hcu : L.contains Bgp.noAdvertise
            · rfl
            · have : L.any isBad = true := Array.any_eq_true'.mpr ⟨_, Array.contains_iff_mem.mp hcu, by simp [isBad]⟩
              rw [this] at hwe; cases hwe.2
          rw [this, Bool.or_false]; exact hna

end Company.Policies.K4

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company Company.Abs

/-- Routes for `p` at a router of tier `τ` below the gateways carry `downTag`, and the network
ASes on their paths are of higher tiers. -/
def TierOK (τ : Nat) (r : Route) : Prop :=
  (τ < 3 → r.communities.contains downTag = true) ∧
  ∀ a, AsSet.single a ∈ r.asPath → 4200000000 ≤ a → τ < asTier a

theorem tiers_le : (List.range network.size).all (fun i => tierOf i ≤ 3) = true := by native_decide

theorem tier_le (i : Nat) (hi : i < network.size) : tierOf i ≤ 3 := by
  have := tiers_le
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  exact this i hi

theorem transfer_tier {p : Prefix} {t s : Nat} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (j : Fin network.size)
    (l : BgpLink) (hl : l ∈ network.routers[j].bgpLinks) (k : Router) (hk : network.routers[l.sender]? = some k)
    {r e z : Route} (hr : Good p t s r) (htr : TierOK (tierOf l.sender) r)
    (he : Bgp.exportRoute k.config l.session.reverse r = .ok (some e))
    (hz : Bgp.importRoute network.routers[j].config l.session e = .ok (some z)) : TierOK (tierOf j.val) z := by
  obtain ⟨_, hpz, pol, outs, es, hpol, ho, hmem, hinfo⟩ := transfer_good hs1 hs3 j l hl k hk hr he hz
  have lf := link_facts j l hl
  have hdir := lf.dir
  have hlt : l.sender < network.size := by
    have := hk; simp only [Array.getElem?_eq_some_iff] at this; exact this.1
  simp only [linkDir, List.all_eq_true] at hdir
  have hd := hdir (r.communities.contains downTag) (by cases r.communities.contains downTag <;> simp) s (by
    rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl <;> simp)
  rw [hk] at hd
  simp only [hpol, ho, List.all_eq_true] at hd
  have hd' := hd _ hmem
  simp only [Bool.not_true, Bool.false_or] at hd'
  by_cases hdn : tierOf j.val < tierOf l.sender
  · simp only [hdn, ↓reduceIte] at hd'
    refine ⟨fun _ => ?_, ?_⟩
    · unfold importAll at hd'
      rcases hinfo with ⟨hnone, hzd⟩ | ⟨pol', outs', es', hpol', ho', hmem', hzd⟩
      · rw [hnone] at hd'; rw [hzd]; simpa [downAfter, lastComms] using hd'
      · rw [hpol'] at hd'; simp only [ho', List.all_eq_true] at hd'
        have := hd' _ hmem'; simp only [Bool.not_true, Bool.false_or] at this
        rw [hzd]; exact this
    · intro a ha ha42
      rw [hpz] at ha
      rcases Array.mem_append.mp ha with ha | ha
      · simp only [List.mem_toArray, List.mem_singleton] at ha
        have : a = l.session.reverse.localAs := by
          simp only [AsSet.single, AsSet.mk.injEq] at ha
          simpa using ha.1
        rw [this, lf.tierS]; exact hdn
      · have := htr.2 a ha ha42; omega
  · by_cases hup : tierOf l.sender < tierOf j.val
    · simp only [hdn, hup, ↓reduceIte, Bool.false_eq_true] at hd'
      have hdown : r.communities.contains downTag = true := htr.1 (by have := tier_le j.val j.isLt; omega)
      simp only [hdown, Bool.not_true, Bool.false_or] at hd'
      unfold importAll at hd'
      exfalso
      rcases hinfo with ⟨hnone, _⟩ | ⟨pol', outs', es', hpol', ho', hmem', _⟩
      · rw [hnone] at hd'; simp at hd'
      · rw [hpol'] at hd'; rw [hdown] at ho'; simp only [ho', List.all_eq_true] at hd'
        have := hd' _ hmem'; simp at this
    · simp [hdn, hup] at hd'

end Company.Policies.K4

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company Company.Abs

theorem wan_path {p : Prefix} {t s : Nat} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (j : Fin network.size)
    (e : Ip × Bgp.Session) (he : e ∈ network.routers[j].externalPeers)
    (ip : Ip) (asPath : AsPath) (comms : CommunitySet) (med : Nat) (origin : OriginType)
    (hord : InOrder t s (announcement ip p asPath comms med origin)) {z : Route}
    (hz : Bgp.importRoute network.routers[j].config e.2 (announcement ip p asPath comms med origin) = .ok (some z)) :
    z.asPath = asPath := by
  have hw := wanOk_of j
  simp only [wanOk, Bool.and_eq_true, Array.all_eq_true'] at hw
  obtain ⟨hcfg, hpeers⟩ := hw
  have hpe := hpeers e he
  obtain ⟨eip, ses⟩ := e
  obtain ⟨hclass, hsvc, ⟨asns, hpath, hasns⟩, hdn, hext, hne, hna⟩ := hord
  obtain ⟨attrs, nhip, hb, _, himpc⟩ := importRoute_some hz
  simp only [Bool.and_eq_true] at hpe
  obtain ⟨heb, hpe⟩ := hpe
  rcases himpc with ⟨hnone, _⟩ | ⟨pol, o, hpol, hproc, hacc, rfl⟩
  · rw [hnone] at hpe; cases hpe
  · rw [hpol] at hpe
    simp only [List.all_eq_true] at hpe
    have hpe' := hpe s (by rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl <;> simp)
    let a := announcement ip p asPath comms med origin
    have hsnd : Snd network.routers[j].config (envC false false s (fun _ => none) (fun _ => none))
        (Bgp.policyContext network.routers[j].config ses .in a) := by
      simp only [configOk, Bool.and_eq_true, Bool.not_eq_true'] at hcfg
      refine ⟨rfl, hcfg.1, rfl, ?_, by simp [envC], by simp [envC], by simp [Bgp.policyContext, envC, a, announcement]⟩
      intro x b hx
      simp only [envC] at hx
      simp only [Bgp.policyContext]
      have hcm : a.communities = communitiesOf a := rfl
      split at hx
      · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
        rw [hcm]; exact hdn
      · split at hx
        · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
          rw [hcm]; exact hext
        · have hsv : ∀ u, 1 ≤ u → u ≤ 3 → a.communities.contains (serviceTag u) = (u == s) := by
            intro u hu1 hu3
            have := hsvc u hu1 hu3
            rw [hcm]
            exact Bool.eq_iff_iff.mpr (this.trans beq_iff_eq.symm)
          split at hx
          · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
            rw [hsv 1 (by omega) (by omega), Bool.beq_comm]
          · split at hx
            · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
              rw [hsv 2 (by omega) (by omega), Bool.beq_comm]
            · split at hx
              · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
                rw [hsv 3 (by omega) (by omega), Bool.beq_comm]
              · cases hx
    cases ho : outcomes network.routers[j].config (envC false false s (fun _ => none) (fun _ => none)) pol with
    | none => rw [ho] at hpe'; cases hpe'
    | some outs =>
      rw [ho] at hpe'
      simp only [List.all_eq_true] at hpe'
      obtain ⟨es, hmem, hout⟩ := process_sound _ _ _ hsnd pol _ outs ho o hproc
      have hwe := hpe' _ hmem
      simp only [hacc, Bool.not_true, Bool.false_or] at hwe
      rw [hout]
      rw [(applyEdits_fields _ es _).2.2.2.2.2.2.2.1]
      simp only [importBase, Route.asPath, Option.map_some, Option.getD_some]
      have : attrs.asPath = asPath := by
        simp only [a, announcement, Option.some.injEq] at hb; rw [← hb]
      exact this

end Company.Policies.K4
