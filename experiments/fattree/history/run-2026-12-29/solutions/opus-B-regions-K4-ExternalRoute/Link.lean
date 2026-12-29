import experiments.fattree.runs.trial.Transfer

/-!
# Links keep the interfaces

`Pt p t i r`: the routes router `i` may hold for the prefix `p` announced with paths of class `t`.
`link_fits_of`: what a link makes of a route of the sender's interface is in the receiver's, when
`linkOK` holds; `edge_ok_of`: when `edgeOK` holds, it makes something of each of them.
-/

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

def netTokB (a : Nat) : Bool :=
  match (toString a).toList with
  | '4' :: '2' :: ds => ds.length == 8 && ds.all isDig
  | _ => false

theorem netTok_of {a : Nat} (h : netTokB a = true) : NetTok a := by
  unfold netTokB at h
  split at h
  · rename_i ds hds
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    exact ⟨ds, hds, h.1, h.2⟩
  · cases h

def linkFactsB (l : BgpLink) : Bool :=
  let caps := l.session.reverse.localEnd.af.capabilities
  l.session.isEbgp && caps.sendCommunity && !caps.sendExtendedCommunity &&
  caps.allowRemoteAsOut == .always && netTokB l.session.remoteAs

/-- The facts about the network the proof uses, computed. -/
def netOK : Bool :=
  tableOK && peersOK && N.routers.all (fun r => policiesOkB r.config (defaultNames r.config)) &&
  N.routers.all (fun r => !Policy.useOutputAttributesFor r.config && r.bgpLinks.all linkFactsB) &&
  (List.range N.size).all (fun i => (above i).all netTokB)

/-- The routes router `i` may hold for `p`. -/
structure Pt (p : Prefix) (t : Nat) (i : Nat) (r : Route) : Prop where
  net : r.network = p
  bgp : r.bgp.isSome = true
  gen : r.generated = false
  nr : r.nonRouting = false
  path : ∃ Nl asns, r.asPath = ((Nl ++ 64500 :: asns).map AsSet.single).toArray ∧ (∀ a ∈ Nl, a ∈ above i) ∧
    WanOK t asns
  ext : r.communities.contains Company.externalTag = true
  down : r.communities.contains Company.downTag = !isGw i
  noAdv : r.communities.contains Bgp.noAdvertise = false
  noExp : r.communities.contains Bgp.noExport = false

section
variable (hnet : netOK = true)

include hnet in
theorem hT : tableOK = true := by
  simp only [netOK, Bool.and_eq_true] at hnet; exact hnet.1.1.1.1

include hnet in
theorem polOK {i : Nat} (hi : i < N.size) : PoliciesOk (N.routers[i]'hi).config (defaultNames (N.routers[i]'hi).config) := by
  simp only [netOK, Bool.and_eq_true, Array.all_eq_true'] at hnet
  exact policiesOk_of (hnet.1.1.2 _ (Array.getElem_mem hi))

include hnet in
theorem aboveTok {i : Nat} (hi : i < N.size) {a : Nat} (ha : a ∈ above i) : NetTok a := by
  simp only [netOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hnet
  exact netTok_of (hnet.2 i hi a ha)

include hnet in
theorem linkFacts {d : Nat} (hd : d < N.size) {l : BgpLink} (hl : l ∈ (N.routers[d]'hd).bgpLinks) :
    l.session.isEbgp = true ∧ l.session.reverse.localEnd.af.capabilities.sendCommunity = true ∧
    l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false ∧
    l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always ∧ NetTok l.session.remoteAs := by
  simp only [netOK, Bool.and_eq_true, Array.all_eq_true'] at hnet
  have := hnet.1.2 _ (Array.getElem_mem hd)
  have h2 := this.2 l hl
  simp only [linkFactsB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  exact ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, netTok_of h2.2⟩

include hnet in
theorem fmt {i : Nat} (hi : i < N.size) : Policy.useOutputAttributesFor (N.routers[i]'hi).config = false := by
  simp only [netOK, Bool.and_eq_true, Array.all_eq_true'] at hnet
  have := hnet.1.2 _ (Array.getElem_mem hi)
  simpa using this.1

end

/-- The oracle of `orc` tells the truth about a route of class `t`. -/
theorem good_orc {c : Configuration} {t : Nat} {ctx : Context} {orig : Route} (hT : tableOK = true)
    (hc : ctx.config = c) (ho : ctx.original = orig) (hu : ctx.useOutputAttributes = false)
    (hk : ctx.outputKind = .bgp) (hp : PathOf t orig.asPath) {down ext : Option Bool}
    (hd : ∀ b, down = some b → orig.communities.contains Company.downTag = b)
    (he : ∀ b, ext = some b → orig.communities.contains Company.externalTag = b) :
    Good c (orc c false t down ext) ctx orig := by
  refine ⟨hc, ho, hu, hk, ?_, ?_, ?_⟩
  · intro name l b hl hb
    simp only [orc, hl, Option.bind_some] at hb
    exact listVal_sound hT hb hp
  · intro name b hb
    simp only [orc, Option.bind_eq_some_iff] at hb
    obtain ⟨e, he', hv⟩ := hb
    exact commVal_sound hd he he' hv
  · intro name l b _ hb
    simp [orc] at hb

theorem contains_unionComms (X : CommunitySet) (lit : Array Community) (c : Community) :
    (unionComms X lit).contains c = (X.contains c || lit.contains c) := by
  unfold unionComms
  rw [contains_ofArray]
  have : (#[X, CommunitySet.ofArray lit].foldl (fun acc s => acc ++ s.toArray) #[]) =
      X.toArray ++ (CommunitySet.ofArray lit).toArray := by simp
  rw [this, Array.contains_append]
  have h2 := contains_ofArray lit c
  simp only [CommunitySet.contains] at h2 ⊢
  rw [h2]

/-- What the writes make of the communities, one at a time. -/
theorem applyWs_contains (orig r0 : Route) (ws : List W) (hb : r0.bgp.isSome = true) (c : Community) :
    (applyWs orig ws r0).communities.contains c =
      match lastComms ws with
      | some lit => orig.communities.contains c || lit.contains c
      | none => r0.communities.contains c := by
  rw [applyWs_comms orig ws r0 none r0.communities hb rfl, ← lastComms_eq]
  cases lastComms ws with
  | none => rfl
  | some lit => exact contains_unionComms _ _ _

theorem contains_after (X : CommunitySet) (ws : List W) (orig : Route) (c : Community) (b : Bool)
    (hX : X.contains c = b) (ho : orig.communities.contains c = b) :
    (match lastComms ws with
      | some lit => orig.communities.contains c || lit.contains c
      | none => X.contains c) = (match lastComms ws with | some lit => b || lit.contains c | none => b) := by
  cases lastComms ws <;> simp [hX, ho]

theorem downAfter_eq (b : Bool) (ws : List W) :
    downAfter b ws = (match lastComms ws with | some lit => b || lit.contains Company.downTag | none => b) := by
  unfold downAfter; cases lastComms ws <;> rfl

theorem litOK_iff (ws : List W) (h : litOK ws = true) :
    (match lastComms ws with | some lit => false || lit.contains Bgp.noAdvertise | none => false) = false ∧
    (match lastComms ws with | some lit => false || lit.contains Bgp.noExport | none => false) = false := by
  unfold litOK at h
  cases hl : lastComms ws with
  | none => simp
  | some lit => simp_all

/-- The facts of the route a sender exports, from the facts of the route it holds. -/
structure Exported (r e : Route) (downE : Bool) (u : Nat) (s : Bgp.Session) : Prop where
  net : e.network = r.network
  bgp : e.bgp.isSome = true
  gen : e.generated = r.generated
  nr : e.nonRouting = false
  path : e.asPath = #[AsSet.single s.localAs] ++ r.asPath
  nh : e.nextHop = .ip s.localIp
  ext : e.communities.contains Company.externalTag = true
  down : e.communities.contains Company.downTag = downE
  noAdv : e.communities.contains Bgp.noAdvertise = false
  noExp : e.communities.contains Bgp.noExport = false

theorem exported_facts {p : Prefix} {t u : Nat} {r pre : Route} {s : Bgp.Session} {ws : List W}
    (hr : Pt p t u r) (hpre : Bgp.preExport s r = some pre) (hEb : s.isEbgp = true)
    (hSC : s.localEnd.af.capabilities.sendCommunity = true)
    (hSE : s.localEnd.af.capabilities.sendExtendedCommunity = false) (hlit : litOK ws = true) :
    Exported r (Bgp.postExport s r.nextHopIp? (applyWs r ws pre)) (downAfter (!isGw u) ws) u s := by
  obtain ⟨pn, pg, pnr, pnh, pb, pa, pc⟩ := preExport_some hpre
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := applyWs_keeps r ws pre
  have hnh : (applyWs r ws pre).nextHopIp? = none := by simp [Route.nextHopIp?, k4, pnh]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := postExport_facts s r.nextHopIp? (applyWs r ws pre) (by rw [k5, pb])
    hEb hSC hSE hnh
  have hc := fun c => applyWs_contains r pre ws pb c
  obtain ⟨la, le⟩ := litOK_iff ws hlit
  refine ⟨by rw [e1, k1, pn], e4, by rw [e2, k2, pg], by rw [e3, k3, pnr], by rw [e5, k6, pa], e6, ?_, ?_, ?_, ?_⟩
  · rw [e7, hc, contains_after _ ws r _ true (by rw [pc]; exact hr.ext) hr.ext]
    cases lastComms ws <;> simp <;> decide
  · rw [e7, hc, contains_after _ ws r _ (!isGw u) (by rw [pc]; exact hr.down) hr.down, downAfter_eq]
    have h1 : Company.downTag.isStandard = true := by decide
    have h2 : Company.downTag.isTransitive = true := by decide
    cases lastComms ws <;> simp [h1, h2]
  · rw [e7, hc, contains_after _ ws r _ false (by rw [pc]; exact hr.noAdv) hr.noAdv, la]; simp
  · rw [e7, hc, contains_after _ ws r _ false (by rw [pc]; exact hr.noExp) hr.noExp, le]; simp

theorem imported_facts {e : Route} {s : Bgp.Session} {attrs : BgpAttrs} {nhip : Ip} (hb : e.bgp = some attrs)
    (ws : List W) :
    (applyWs e ws (importBase s e attrs nhip)).network = e.network ∧
    (applyWs e ws (importBase s e attrs nhip)).bgp.isSome = true ∧
    (applyWs e ws (importBase s e attrs nhip)).generated = e.generated ∧
    (applyWs e ws (importBase s e attrs nhip)).nonRouting = e.nonRouting ∧
    (applyWs e ws (importBase s e attrs nhip)).asPath = e.asPath ∧
    (applyWs e ws (importBase s e attrs nhip)).nextHop = .ip nhip ∧
    ∀ c b, e.communities.contains c = b → (applyWs e ws (importBase s e attrs nhip)).communities.contains c =
      (match lastComms ws with | some lit => b || lit.contains c | none => b) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := importBase_facts s e attrs nhip hb
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := applyWs_keeps e ws (importBase s e attrs nhip)
  refine ⟨by rw [k1, b1], by rw [k5, b4], by rw [k2, b2], by rw [k3, b3], by rw [k6, b5], by rw [k4, b7], ?_⟩
  intro c b hcb
  rw [applyWs_contains e _ ws b4 c, contains_after _ ws e c b (by rw [b6]; exact hcb) hcb]

theorem process_ok_import {c : Configuration} {s : Bgp.Session} {e : Route} {attrs : BgpAttrs} {nhip : Ip}
    {pol : RoutingPolicy} {o : Outcome} {O : Oracle} (hG : Good c O (Bgp.policyContext c s .in e) e)
    (ho : process (Bgp.policyContext c s .in e) pol (importBase s e attrs nhip) = .ok o)
    {outs : List (Policy.Result × AS)} (houts : acallList c O 255 pol.statements.toList {} = some outs) :
    ∃ r a, (r, a) ∈ outs ∧ o.accepted = r.value ∧ o.output = applyWs e a.writes (importBase s e attrs nhip) :=
  process_sound hG ho houts

theorem importOuts_cases {c : Configuration} {O : Oracle} {s : Bgp.Session} {outs : List (Policy.Result × AS)}
    (h : importOuts c O s = some outs) :
    (s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none ∧ outs = [({ value := true }, {})]) ∨
    ∃ pol, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol ∧
      acallList c O 255 pol.statements.toList {} = some outs := by
  unfold importOuts at h
  cases hi : s.localEnd.af.importPolicy with
  | none => simp only [hi, Option.some.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  | some name =>
    simp only [hi] at h
    cases hf : c.routingPolicies.find? name with
    | none => simp only [hf, Option.some.injEq] at h; exact Or.inl ⟨by simp [hf], h.symm⟩
    | some p => simp only [hf] at h; exact Or.inr ⟨p, by simp [hf], h⟩

section
variable (hnet : netOK = true)

include hnet in
/-- **A link keeps the interfaces.** -/
theorem link_fits_of {p : Prefix} {t : Nat} {d : Nat} (hd : d < N.size) {l : BgpLink}
    (hl : l ∈ (N.routers[d]'hd).bgpLinks) (hs : l.sender < N.size) (hok : linkOK t d l = true)
    {r : Route} (hr : Pt p t l.sender r) {z : Route}
    (hz : Smt.transfer (N.routers[l.sender]'hs).config (N.routers[d]'hd).config l.session r = .ok (some z)) :
    Pt p t d z := by
  obtain ⟨hEb, hSC, hSE, _, hTok⟩ := linkFacts hnet hd hl
  have hEb' : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using hEb
  obtain ⟨e, hex, him⟩ := PrefixProof.of_transfer hz
  obtain ⟨pre, pol, o, hpre, hpol, ho, hacc, rfl⟩ := exportRoute_some hex
  obtain ⟨Nl, asns, hpath, hNl, hw⟩ := hr.path
  have hPath : PathOf t r.asPath := ⟨Nl, asns, hpath, fun a ha => aboveTok hnet hs (hNl a ha), hw⟩
  unfold linkOK at hok
  rw [dif_pos ⟨hs, hd⟩] at hok
  simp only [exportOuts, hpol] at hok
  split at hok
  · cases hok
  · rename_i outs houts
    have hG1 := good_orc (t := t) (hT hnet) (c := (N.routers[l.sender]'hs).config)
      (ctx := Bgp.policyContext (N.routers[l.sender]'hs).config l.session.reverse .out r) (orig := r) rfl rfl
      (by simp [Bgp.policyContext, fmt hnet hs]) rfl hPath (down := some !isGw l.sender) (ext := some true)
      (fun b hb => by cases hb; exact hr.down) (fun b hb => by cases hb; exact hr.ext)
    obtain ⟨res, a, hm, hres, hout⟩ := process_sound hG1 ho houts
    have hall := (List.all_eq_true.mp hok) (res, a) hm
    rw [← hres, hacc] at hall
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall
    obtain ⟨hlit, himp⟩ := hall
    rw [hout] at him
    have hE := exported_facts hr hpre hEb' hSC hSE hlit
    generalize hE' : Bgp.postExport l.session.reverse r.nextHopIp? (applyWs r a.writes pre) = e at him hE
    obtain ⟨attrs, nhip, hb, _, _, hcase⟩ := importRoute_some him
    have hPathE : PathOf t e.asPath := by
      refine ⟨l.session.remoteAs :: Nl, asns, ?_, ?_, hw⟩
      · rw [hE.path, hpath]; simp [Bgp.Session.reverse]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hTok
        · exact aboveTok hnet hs (hNl x hx)
    have hG2 := good_orc (t := t) (hT hnet) (c := (N.routers[d]'hd).config)
      (ctx := Bgp.policyContext (N.routers[d]'hd).config l.session .in e) (orig := e) rfl rfl
      (by simp [Bgp.policyContext, fmt hnet hd]) rfl hPathE (down := some (downAfter (!isGw l.sender) a.writes))
      (ext := some true) (fun b hb => by cases hb; exact hE.down) (fun b hb => by cases hb; exact hE.ext)
    split at himp
    · cases himp
    · rename_i outs2 houts2
      -- the import outcome that happened
      obtain ⟨a2, r2, hm2', hv2, rfl⟩ : ∃ (a2 : AS) (r2 : Policy.Result), (r2, a2) ∈ outs2 ∧ r2.value = true ∧
          z = applyWs e a2.writes (importBase l.session e attrs nhip) := by
        rcases importOuts_cases houts2 with ⟨hnone, rfl⟩ | ⟨pol2, hpol2, hac2⟩
        · rcases hcase with ⟨_, rfl⟩ | ⟨pol, o, hp, _⟩
          · exact ⟨{}, { value := true }, List.mem_singleton_self _, rfl, rfl⟩
          · rw [hnone] at hp; cases hp
        · rcases hcase with ⟨hn, _⟩ | ⟨pol, o2, hp, ho2, hacc2, rfl⟩
          · rw [hpol2] at hn; cases hn
          · rw [hpol2] at hp; cases hp
            obtain ⟨r2, a2, hm2, hres2, hout2⟩ := process_sound hG2 ho2 hac2
            exact ⟨a2, r2, hm2, by rw [← hres2, hacc2], hout2⟩
      have h2 := (List.all_eq_true.mp himp) (r2, a2) hm2'
      simp only [hv2, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨⟨hlit2, hdown2⟩, habove⟩, hsub⟩ := h2
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := imported_facts (s := l.session) (nhip := nhip) hb a2.writes
      obtain ⟨la, le⟩ := litOK_iff a2.writes hlit2
      refine ⟨?_, i2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [i1, hE.net, hr.net]
      · rw [i3, hE.gen, hr.gen]
      · rw [i4, hE.nr]
      · refine ⟨l.session.remoteAs :: Nl, asns, ?_, ?_, hw⟩
        · rw [i5, hE.path, hpath]; simp [Bgp.Session.reverse]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.contains_iff_mem.mp habove
          · simp only [subsetB, List.all_eq_true] at hsub
            exact List.contains_iff_mem.mp (hsub x (hNl x hx))
      · rw [i7 _ true hE.ext]; cases lastComms a2.writes <;> simp
      · rw [i7 _ _ hE.down, ← hdown2, downAfter_eq (downAfter _ _) a2.writes]
      · rw [i7 _ false hE.noAdv, la]
      · rw [i7 _ false hE.noExp, le]

end

end Company.Regions.K4.Trial
