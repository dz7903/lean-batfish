import experiments.fattree.runs.trial.Transfer
import experiments.fattree.spec.Spec

/-!
# What crosses a link, abstracted

The communities that matter (`Kc`: the tenants', `downTag`, `externalTag`, `NO_EXPORT`,
`NO_ADVERTISE`) decide what crosses a BGP link of the fat tree: `absCross` computes, from their
membership in a route, whether the route crosses the link and their membership after it.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Policy

/-- The communities the policies test and the properties state. -/
def Kc : List Community :=
  ((List.range 8).map fun t => tenantTag (t + 1)) ++ [downTag, externalTag, Bgp.noExport, Bgp.noAdvertise]

/-! ## Pre- and post-export -/

theorem preExport_some {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.communities = r.communities ∧ pre.bgp.isSome ∧ pre.nextHop = .discard ∧
    pre.nonRouting = false ∧ pre.nonForwarding = false ∧ pre.network = r.network ∧
    pre.bgp.map (·.asPath) = r.bgp.map (·.asPath) ∧ pre.generated = r.generated := by
  unfold Bgp.preExport at h
  cases hb : r.bgp with
  | none => simp [hb] at h
  | some attrs =>
    simp only [hb, bind, Option.bind_eq_some_iff, guard, failure, pure, Option.pure_def] at h
    obtain ⟨w, hw, h⟩ := h
    simp only [Option.some.injEq] at hw
    subst hw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
    simp only [Option.some.injEq] at h
    subst h
    simp [Route.communities, hb]

theorem preExport_exists {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs)
    (he : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) :
    ∃ pre, Bgp.preExport s r = some pre := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hb, he, hm, hna, hne, guard, Bgp.allowAsPathOut, bind, Option.bind, pure, failure]

theorem postExport_comm {s : Bgp.Session} {nh : Option Ip} {o : Route} (he : s.isEbgp = true)
    (hc : s.localEnd.af.capabilities.sendCommunity = true)
    (hx : s.localEnd.af.capabilities.sendExtendedCommunity = false) {c : Community}
    (hcs : c.isStandard = true) :
    (Bgp.postExport s nh o).communities.contains c = o.communities.contains c := by
  cases c with
  | standard v =>
    simp only [Bgp.postExport, Route.communities, he, hc, hx, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false, Option.map_some, Option.getD_some, Bgp.dropNonTransitive]
    simp only [CommunitySet.contains, CommunitySet.filter, Array.contains_iff_mem, Array.mem_filter]
    cases o.bgp <;> simp [Community.isStandard, Community.isTransitive, Array.filter_empty]
  | extended => simp [Community.isStandard] at hcs
  | large => simp [Community.isStandard] at hcs


/-! ## Congruence: the verdicts read only the communities of `Kc` -/

def csmeComms : CommunitySetMatchExpr → List Community
  | .hasCommunity (.is c) => [c]
  | .acl lines => lines.toList.flatMap fun (_, e) => match e with
    | .hasCommunity (.is c) => [c]
    | _ => []
  | _ => []

theorem csmeVal_congr {κ1 κ2 : Community → Bool} :
    ∀ (e : CommunitySetMatchExpr), (∀ c ∈ csmeComms e, κ1 c = κ2 c) → csmeVal κ1 e = csmeVal κ2 e := by
  intro e h
  match e with
  | .hasCommunity (.is c) => simp only [csmeVal]; rw [h c (by simp [csmeComms])]
  | .acl ⟨lines⟩ =>
    simp only [csmeVal]
    simp only [csmeComms, List.mem_flatMap] at h
    induction lines with
    | nil => rfl
    | cons x rest ih =>
      obtain ⟨a, e⟩ := x
      simp only [List.foldr_cons]
      rw [ih (fun c ⟨y, hy, hc⟩ => h c ⟨y, List.mem_cons_of_mem _ hy, hc⟩)]
      split
      · rename_i c
        rw [h c ⟨(LineAction.permit, .hasCommunity (.is c)), List.mem_cons_self .., by simp⟩]
      · rfl
  | .hasCommunity (.inSet _) | .hasCommunity (.matchAll _) | .hasCommunity (.matchAny _)
  | .hasCommunity (.not _) | .hasCommunity (.regex _ _) | .hasCommunity (.reference _)
  | .hasCommunity .allStandard | .hasCommunity .allExtended | .hasCommunity .allLarge
  | .hasCommunity (.acl _) | .hasCommunity (.standardHigh _) | .hasCommunity (.standardLow _)
  | .hasCommunity .routeTargetExtended | .hasCommunity .siteOfOriginExtended
  | .hasCommunity .vpnDistinguisherExtended | .hasCommunity (.opaqueExtended _ _)
  | .hasCommunity (.extendedGlobalAdmin _) | .hasCommunity (.extendedGlobalAdminHigh _)
  | .hasCommunity (.extendedGlobalAdminLow _) | .hasCommunity (.extendedLocalAdmin _)
  | .hasSize _ | .matchAll _ | .matchAny _ | .not _ | .regex _ _ | .reference _ => rfl

def guardsIn (cfg : Configuration) : Body → Bool
  | .final _ _ => true
  | .dflt => true
  | .ite g t e => (match g with
      | .comm name => ((cfg.communitySetMatchExprs.find? name).map fun e =>
          (csmeComms e).all Kc.contains).getD true
      | .pfx _ => true) && guardsIn cfg t && guardsIn cfg e

theorem absBody_congr {cfg : Configuration} {κ1 κ2 : Community → Bool} {pv : String → Bool}
    (h : ∀ c ∈ Kc, κ1 c = κ2 c) :
    ∀ (b : Body), guardsIn cfg b = true → absBody cfg κ1 pv b = absBody cfg κ2 pv b
  | .final _ _, _ => rfl
  | .dflt, _ => rfl
  | .ite g t e, hg => by
    simp only [guardsIn, Bool.and_eq_true] at hg
    obtain ⟨⟨hg, ht⟩, he⟩ := hg
    simp only [absBody]
    rw [absBody_congr h t ht, absBody_congr h e he]
    congr 1
    cases g with
    | comm name =>
      simp only [guardVal]
      cases hf : cfg.communitySetMatchExprs.find? name with
      | none => rfl
      | some ex =>
        simp only [hf, Option.map_some, Option.getD_some, List.all_eq_true,
          List.contains_iff_mem] at hg
        simp only [Option.bind_some]
        exact csmeVal_congr ex fun c hc => h c (hg c hc)
    | pfx name => rfl

/-! ## Crossing a link -/

/-- Add the communities `L` (if any) to the membership `κ`. -/
def addL (κ : Community → Bool) (L : Option (Array Community)) : Community → Bool :=
  fun c => κ c || (L.map fun L => (CommunitySet.ofArray L).contains c).getD false

theorem commsOut_contains (C : CommunitySet) (L : Option (Array Community)) (c : Community) :
    (commsOut C true C L).contains c = addL C.contains L c := by
  cases L with
  | none => simp [commsOut, addL]
  | some L =>
    simp only [commsOut, ↓reduceIte, addL, Option.map_some, Option.getD_some]
    rw [Bool.eq_iff_iff, contains_ofArray]
    simp only [Array.empty_append, Array.mem_append, Bool.or_eq_true]
    simp [CommunitySet.contains]

/-- What crosses a link: `none` if the policies are outside the fragment, `some none` if the
route is refused, `some (some κ')` if it crosses with membership `κ'`. -/
def absCross (kc jc : Configuration) (expName : String) (impName : Option String)
    (κ : Community → Bool) : Option (Option (Community → Bool)) := do
  let bE ← wrapperBody kc expName
  if !guardsIn kc bE then none
  let (a1, L1) ← absBody kc κ (fun _ => false) bE
  if !a1 then return none
  let n ← impName
  let bI ← rmBody jc n
  if !guardsIn jc bI then none
  let (a2, L2) ← absBody jc (addL κ L1) (fun _ => false) bI
  if !a2 then return none
  return some (addL (addL κ L1) L2)


theorem Kc_standard : ∀ c ∈ Kc, c.isStandard = true := by decide

theorem postExport_facts {s : Bgp.Session} {nh : Option Ip} {o : Route} (he : s.isEbgp = true)
    (hnh : o.nextHop = .discard) :
    (Bgp.postExport s nh o).network = o.network ∧
    (Bgp.postExport s nh o).nextHop = .ip s.localIp ∧
    (Bgp.postExport s nh o).nonRouting = o.nonRouting ∧
    (Bgp.postExport s nh o).nonForwarding = o.nonForwarding ∧
    (Bgp.postExport s nh o).bgp.isSome ∧
    (Bgp.postExport s nh o).asPath = #[AsSet.single s.localAs] ++ o.asPath ∧
    (Bgp.postExport s nh o).nextHopIp? = some s.localIp ∧
    (Bgp.postExport s nh o).generated = o.generated := by
  simp [Bgp.postExport, he, hnh, Route.nextHopIp?, Route.asPath]
  cases o.bgp <;> simp

theorem exportRoute_none {c : Configuration} {s : Bgp.Session} {r : Route}
    (h : Bgp.preExport s r = none) : Bgp.exportRoute c s r = .ok none := by
  unfold Bgp.exportRoute; simp [h, pure, Except.pure]

theorem cross_safe {kc jc : Configuration} {s' s : Bgp.Session} {impName : Option String}
    {κ : Community → Bool} {res : Option (Community → Bool)} {r e z : Route}
    (hfk : useOutputAttributesFor kc = false) (hfj : useOutputAttributesFor jc = false)
    (hrk : ∀ name l, kc.routeFilterLists.find? name = some l → l.permits r.network = false)
    (hrj : ∀ name l, jc.routeFilterLists.find? name = some l → l.permits r.network = false)
    (heb : s'.isEbgp = true) (hsc : s'.localEnd.af.capabilities.sendCommunity = true)
    (hsx : s'.localEnd.af.capabilities.sendExtendedCommunity = false)
    (himp : s.localEnd.af.importPolicy = impName)
    (hκ : ∀ c ∈ Kc, r.communities.contains c = κ c)
    (habs : absCross kc jc s'.localEnd.af.exportPolicy impName κ = some res)
    (he : Bgp.exportRoute kc s' r = .ok (some e)) (hz : Bgp.importRoute jc s e = .ok (some z)) :
    ∃ κ2, res = some κ2 ∧ (∀ c ∈ Kc, z.communities.contains c = κ2 c) ∧ z.network = r.network ∧
      z.nonRouting = false ∧ z.nonForwarding = false ∧ z.bgp.isSome ∧
      z.nextHop = .ip s'.localIp ∧ z.asPath = #[AsSet.single s'.localAs] ++ r.asPath ∧
      z.generated = r.generated := by
  -- The export side.
  cases hw : wrapperBody kc s'.localEnd.af.exportPolicy with
  | none => simp [absCross, hw] at habs
  | some bE =>
  cases hgE : guardsIn kc bE with
  | false => simp [absCross, hw, hgE] at habs
  | true =>
  have hcE := absBody_congr (cfg := kc) (pv := fun _ => false) hκ bE hgE
  cases hbE : absBody kc κ (fun _ => false) bE with
  | none => simp [absCross, hw, hgE, hbE] at habs
  | some p1 =>
  obtain ⟨a1, L1⟩ := p1
  cases hpre : Bgp.preExport s' r with
  | none => rw [exportRoute_none hpre] at he; cases he
  | some pre =>
  obtain ⟨pc, pb, pnh, pnr, pnf, pnet, pas, pgen⟩ := preExport_some hpre
  obtain ⟨o', ko, co, hex⟩ := export_eq hw hfk hrk (hcE.trans hbE) hpre
  cases a1 with
  | false => rw [hex] at he; cases he
  | true =>
  rw [hex] at he
  simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at he
  subst he
  have ho'nh : o'.nextHop = .discard := ko.2.1.trans pnh
  obtain ⟨enet, enh, enr, enf, eb, eas, enhip, egen⟩ := postExport_facts (nh := r.nextHopIp?) heb ho'nh
  -- Membership after export.
  have hκ1 : ∀ c ∈ Kc, (Bgp.postExport s' r.nextHopIp? o').communities.contains c = addL κ L1 c := by
    intro c hc
    rw [postExport_comm heb hsc hsx (Kc_standard c hc), co, pb, pc, commsOut_contains]
    simp only [addL, hκ c hc]
  -- The import side.
  cases himpn : impName with
  | none => simp [absCross, hw, hgE, hbE, himpn] at habs
  | some n =>
  cases hrm : rmBody jc n with
  | none => simp [absCross, hw, hgE, hbE, himpn, hrm] at habs
  | some bI =>
  cases hgI : guardsIn jc bI with
  | false => simp [absCross, hw, hgE, hbE, himpn, hrm, hgI] at habs
  | true =>
  have hcI := absBody_congr (cfg := jc) (pv := fun _ => false) hκ1 bI hgI
  cases hbI : absBody jc (addL κ L1) (fun _ => false) bI with
  | none => simp [absCross, hw, hgE, hbE, himpn, hrm, hgI, hbI] at habs
  | some p2 =>
  obtain ⟨a2, L2⟩ := p2
  obtain ⟨attrsE, hattrsE⟩ := Option.isSome_iff_exists.mp eb
  have hrj' : ∀ name l, jc.routeFilterLists.find? name = some l → l.permits (Bgp.postExport s' r.nextHopIp? o').network = false := by
    rw [enet, ko.1, pnet]; exact hrj
  obtain ⟨o2, k2, c2, hix⟩ := import_eq (himp.trans himpn) hrm hfj hrj' hattrsE enhip (hcI.trans hbI)
  rw [hix] at hz
  split at hz
  · cases hz
  · cases a2 with
    | false => simp at hz
    | true =>
    simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at hz
    subst hz
    refine ⟨addL (addL κ L1) L2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [absCross, hw, hgE, hbE, himpn, hrm, hgI, hbI] at habs; rw [← habs]
    · intro c hc
      have hec : attrsE.communities = (Bgp.postExport s' r.nextHopIp? o').communities := by
        simp [Route.communities, hattrsE]
      rw [c2, hec, commsOut_contains]
      simp only [addL, hκ1 c hc]
    · rw [k2.1]; simp only []; rw [enet, ko.1, pnet]
    · rw [k2.2.2.2.1]; simp only []; rw [enr, ko.2.2.2.1, pnr]
    · rw [k2.2.2.2.2.1]; simp only []; rw [enf, ko.2.2.2.2.1, pnf]
    · rw [k2.2.2.2.2.2.1]; rfl
    · rw [k2.2.1]
    · have := k2.2.2.2.2.2.2.1
      simp only [Route.asPath] at eas ⊢
      rw [this]
      simp only [Option.map_some, Option.getD_some]
      rw [hattrsE] at eas
      simp only [Option.map_some, Option.getD_some] at eas
      rw [eas, ko.2.2.2.2.2.2.1, pas]
    · rw [k2.2.2.2.2.2.2.2.2]; simp only []; rw [egen, ko.2.2.2.2.2.2.2.2, pgen]


theorem cross_live {kc jc : Configuration} {s' s : Bgp.Session} {impName : Option String}
    {κ κ2 : Community → Bool} {r : Route} {attrs : BgpAttrs}
    (hfk : useOutputAttributesFor kc = false) (hfj : useOutputAttributesFor jc = false)
    (hrk : ∀ name l, kc.routeFilterLists.find? name = some l → l.permits r.network = false)
    (hrj : ∀ name l, jc.routeFilterLists.find? name = some l → l.permits r.network = false)
    (heb : s'.isEbgp = true) (hsc : s'.localEnd.af.capabilities.sendCommunity = true)
    (hsx : s'.localEnd.af.capabilities.sendExtendedCommunity = false)
    (hmode : s'.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (himp : s.localEnd.af.importPolicy = impName)
    (hκ : ∀ c ∈ Kc, r.communities.contains c = κ c)
    (hb : r.bgp = some attrs) (hna : κ Bgp.noAdvertise = false) (hne : κ Bgp.noExport = false)
    (hloop : Bgp.AsPath.containsAs (#[AsSet.single s'.localAs] ++ r.asPath) s.localAs = false)
    (habs : absCross kc jc s'.localEnd.af.exportPolicy impName κ = some (some κ2)) :
    ∃ e z, Bgp.exportRoute kc s' r = .ok (some e) ∧ Bgp.importRoute jc s e = .ok (some z) ∧
      z.nextHop = .ip s'.localIp := by
  have hcomm : r.communities = attrs.communities := by simp [Route.communities, hb]
  obtain ⟨pre, hpre⟩ := preExport_exists hb heb hmode
    (by rw [← hcomm, hκ _ (by decide), hna]) (by rw [← hcomm, hκ _ (by decide), hne])
  cases hw : wrapperBody kc s'.localEnd.af.exportPolicy with
  | none => simp [absCross, hw] at habs
  | some bE =>
  cases hgE : guardsIn kc bE with
  | false => simp [absCross, hw, hgE] at habs
  | true =>
  have hcE := absBody_congr (cfg := kc) (pv := fun _ => false) hκ bE hgE
  cases hbE : absBody kc κ (fun _ => false) bE with
  | none => simp [absCross, hw, hgE, hbE] at habs
  | some p1 =>
  obtain ⟨a1, L1⟩ := p1
  cases a1 with
  | false => simp [absCross, hw, hgE, hbE] at habs
  | true =>
  obtain ⟨pc, pb, pnh, pnr, pnf, pnet, pas, pgen⟩ := preExport_some hpre
  obtain ⟨o', ko, co, hex⟩ := export_eq hw hfk hrk (hcE.trans hbE) hpre
  simp only [↓reduceIte] at hex
  have ho'nh : o'.nextHop = .discard := ko.2.1.trans pnh
  obtain ⟨enet, enh, enr, enf, eb, eas, enhip, egen⟩ := postExport_facts (nh := r.nextHopIp?) heb ho'nh
  have hκ1 : ∀ c ∈ Kc, (Bgp.postExport s' r.nextHopIp? o').communities.contains c = addL κ L1 c := by
    intro c hc
    rw [postExport_comm heb hsc hsx (Kc_standard c hc), co, pb, pc, commsOut_contains]
    simp only [addL, hκ c hc]
  cases himpn : impName with
  | none => simp [absCross, hw, hgE, hbE, himpn] at habs
  | some n =>
  cases hrm : rmBody jc n with
  | none => simp [absCross, hw, hgE, hbE, himpn, hrm] at habs
  | some bI =>
  cases hgI : guardsIn jc bI with
  | false => simp [absCross, hw, hgE, hbE, himpn, hrm, hgI] at habs
  | true =>
  have hcI := absBody_congr (cfg := jc) (pv := fun _ => false) hκ1 bI hgI
  cases hbI : absBody jc (addL κ L1) (fun _ => false) bI with
  | none => simp [absCross, hw, hgE, hbE, himpn, hrm, hgI, hbI] at habs
  | some p2 =>
  obtain ⟨a2, L2⟩ := p2
  cases a2 with
  | false => simp [absCross, hw, hgE, hbE, himpn, hrm, hgI, hbI] at habs
  | true =>
  obtain ⟨attrsE, hattrsE⟩ := Option.isSome_iff_exists.mp eb
  have hrj' : ∀ name l, jc.routeFilterLists.find? name = some l →
      l.permits (Bgp.postExport s' r.nextHopIp? o').network = false := by
    rw [enet, ko.1, pnet]; exact hrj
  obtain ⟨o2, k2, c2, hix⟩ := import_eq (himp.trans himpn) hrm hfj hrj' hattrsE enhip (hcI.trans hbI)
  have hloop' : Bgp.AsPath.containsAs attrsE.asPath s.localAs = false := by
    have h1 : attrsE.asPath = (Bgp.postExport s' r.nextHopIp? o').asPath := by
      simp [Route.asPath, hattrsE]
    rw [h1, eas]
    have h2 : o'.asPath = r.asPath := by
      simp only [Route.asPath]; rw [ko.2.2.2.2.2.2.1, pas]
    rw [h2]; exact hloop
  refine ⟨_, o2, hex, ?_, ?_⟩
  · rw [hix, hloop']; rfl
  · rw [k2.2.1]


/-! ## Importing from a peer outside the network -/

def absImport (jc : Configuration) (impName : Option String) (κ : Community → Bool) :
    Option (Option (Community → Bool)) := do
  let n ← impName
  let bI ← rmBody jc n
  if !guardsIn jc bI then none
  let (a2, L2) ← absBody jc κ (fun _ => false) bI
  if !a2 then return none
  return some (addL κ L2)

theorem import_abs {jc : Configuration} {s : Bgp.Session} {impName : Option String}
    {κ : Community → Bool} {res : Option (Community → Bool)} {r : Route} {attrs : BgpAttrs} {nh : Ip}
    (hfj : useOutputAttributesFor jc = false)
    (hrj : ∀ name l, jc.routeFilterLists.find? name = some l → l.permits r.network = false)
    (himp : s.localEnd.af.importPolicy = impName)
    (hκ : ∀ c ∈ Kc, r.communities.contains c = κ c) (hb : r.bgp = some attrs)
    (hnh : r.nextHopIp? = some nh)
    (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    (habs : absImport jc impName κ = some res) :
    (res = none → Bgp.importRoute jc s r = .ok none) ∧
    ∀ κ2, res = some κ2 → ∃ z, Bgp.importRoute jc s r = .ok (some z) ∧ (∀ c ∈ Kc, z.communities.contains c = κ2 c) ∧
        z.network = r.network ∧ z.nonRouting = r.nonRouting ∧ z.nonForwarding = r.nonForwarding ∧
        z.bgp.isSome ∧ z.nextHop = .ip nh ∧ z.asPath = r.asPath ∧ z.generated = r.generated := by
  cases himpn : impName with
  | none => simp [absImport, himpn] at habs
  | some n =>
  cases hrm : rmBody jc n with
  | none => simp [absImport, himpn, hrm] at habs
  | some bI =>
  cases hgI : guardsIn jc bI with
  | false => simp [absImport, himpn, hrm, hgI] at habs
  | true =>
  have hcI := absBody_congr (cfg := jc) (pv := fun _ => false) hκ bI hgI
  cases hbI : absBody jc κ (fun _ => false) bI with
  | none => simp [absImport, himpn, hrm, hgI, hbI] at habs
  | some p2 =>
  obtain ⟨a2, L2⟩ := p2
  obtain ⟨o2, k2, c2, hix⟩ := import_eq (himp.trans himpn) hrm hfj hrj hb hnh (hcI.trans hbI)
  rw [hloop] at hix
  cases a2 with
  | false =>
    simp [absImport, himpn, hrm, hgI, hbI] at habs
    subst habs
    exact ⟨fun _ => (by simpa using hix), fun κ2 h => (by cases h)⟩
  | true =>
    simp [absImport, himpn, hrm, hgI, hbI] at habs
    subst habs
    refine ⟨fun h => (by cases h), fun κ2 hκ2 => ?_⟩
    simp only [Option.some.injEq] at hκ2
    subst hκ2
    refine ⟨o2, by simpa using hix, ?_, k2.1, k2.2.2.2.1, k2.2.2.2.2.1, k2.2.2.2.2.2.1, k2.2.1, ?_, ?_⟩
    · intro c hc
      have hec : attrs.communities = r.communities := by simp [Route.communities, hb]
      rw [c2, hec, commsOut_contains]
      simp only [addL, hκ c hc]
    · have := k2.2.2.2.2.2.2.1
      simp only [Route.asPath, this, hb, Option.map_some, Option.getD_some]
    · rw [k2.2.2.2.2.2.2.2.2]

end FatTree.Exits.K20.Trial
