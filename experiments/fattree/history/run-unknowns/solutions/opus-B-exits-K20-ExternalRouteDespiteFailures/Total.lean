import experiments.fattree.runs.trial.Router

/-!
# Updates never fail

The library's `update_ok` needs `Network.stepCheck`, whose policy check (`callOk`) refuses
community lists compiled as `acl`; the fat tree's BGP policies use them. Here the BGP export and
import policies are shown total through the fragment (`absBody` is defined on every route), the
redistribution policies through `callOk`, and the rest of the update from the per-router facts.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning Std.Do

/-! ## Total route maps -/

def csmeTotal : CommunitySetMatchExpr → Bool
  | .hasCommunity (.is _) => true
  | .acl lines => lines.toList.all fun (a, e) => match a, e with
    | .permit, .hasCommunity (.is _) => true
    | _, _ => false
  | _ => false

theorem csmeVal_total (κ : Community → Bool) :
    ∀ (e : CommunitySetMatchExpr), csmeTotal e = true → ∃ b, csmeVal κ e = some b := by
  intro e h
  match e with
  | .hasCommunity (.is c) => exact ⟨_, rfl⟩
  | .acl ⟨lines⟩ =>
    simp only [csmeTotal, List.all_eq_true] at h
    simp only [csmeVal]
    induction lines with
    | nil => exact ⟨false, rfl⟩
    | cons x rest ih =>
      obtain ⟨b', hb'⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      obtain ⟨a, e⟩ := x
      have hx := h (a, e) (List.mem_cons_self ..)
      have hae : ∃ c, a = .permit ∧ e = .hasCommunity (.is c) := by
        revert hx; split
        · rename_i c h1 h2; intro; exact ⟨c, h1, h2⟩
        · simp
      obtain ⟨c, rfl, rfl⟩ := hae
      simp only [List.foldr_cons]
      rw [hb']; exact ⟨_, rfl⟩
  | .hasCommunity (.inSet _) | .hasCommunity (.matchAll _) | .hasCommunity (.matchAny _)
  | .hasCommunity (.not _) | .hasCommunity (.regex _ _) | .hasCommunity (.reference _)
  | .hasCommunity .allStandard | .hasCommunity .allExtended | .hasCommunity .allLarge
  | .hasCommunity (.acl _) | .hasCommunity (.standardHigh _) | .hasCommunity (.standardLow _)
  | .hasCommunity .routeTargetExtended | .hasCommunity .siteOfOriginExtended
  | .hasCommunity .vpnDistinguisherExtended | .hasCommunity (.opaqueExtended _ _)
  | .hasCommunity (.extendedGlobalAdmin _) | .hasCommunity (.extendedGlobalAdminHigh _)
  | .hasCommunity (.extendedGlobalAdminLow _) | .hasCommunity (.extendedLocalAdmin _)
  | .hasSize _ | .matchAll _ | .matchAny _ | .not _ | .regex _ _ | .reference _ =>
    simp [csmeTotal] at h

def bodyTotal (cfg : Configuration) : Body → Bool
  | .final _ _ => true
  | .dflt => true
  | .ite g t e => (match g with
      | .comm name => ((cfg.communitySetMatchExprs.find? name).map csmeTotal).getD false
      | .pfx name => (cfg.routeFilterLists.find? name).isSome) && bodyTotal cfg t && bodyTotal cfg e

theorem absBody_total (cfg : Configuration) (κ : Community → Bool) (pv : String → Bool) :
    ∀ (b : Body), bodyTotal cfg b = true → ∃ res, absBody cfg κ pv b = some res
  | .final _ _, _ => ⟨_, rfl⟩
  | .dflt, _ => ⟨_, rfl⟩
  | .ite g t e, h => by
    simp only [bodyTotal, Bool.and_eq_true] at h
    obtain ⟨⟨hg, ht⟩, he⟩ := h
    obtain ⟨rt, hrt⟩ := absBody_total cfg κ pv t ht
    obtain ⟨re, hre⟩ := absBody_total cfg κ pv e he
    have hv : ∃ v, guardVal cfg κ pv g = some v := by
      cases g with
      | comm name =>
        dsimp only at hg
        simp only [guardVal]
        cases hf : cfg.communitySetMatchExprs.find? name with
        | none => rw [hf] at hg; simp at hg
        | some ex =>
          rw [hf] at hg
          simp only [Option.map_some, Option.getD_some] at hg
          obtain ⟨b, hb⟩ := csmeVal_total κ ex hg
          exact ⟨b, by simp [hb]⟩
      | pfx name => dsimp only at hg; simp only [guardVal, hg, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hv
    simp only [absBody, hv, Option.bind_some]
    cases v
    · exact ⟨re, hre⟩
    · exact ⟨rt, hrt⟩

/-- The values of the prefix guards on network `n`. -/
def pvOf (cfg : Configuration) (net : Prefix) (name : String) : Bool :=
  ((cfg.routeFilterLists.find? name).map (·.permits net)).getD false

theorem pvOf_spec (cfg : Configuration) (net : Prefix) :
    ∀ name l, cfg.routeFilterLists.find? name = some l → l.permits net = pvOf cfg net name := by
  intro name l h; simp [pvOf, h]

theorem exportRoute_total {c : Configuration} {s : Bgp.Session} {b : Body}
    (hw : wrapperBody c s.localEnd.af.exportPolicy = some b) (ht : bodyTotal c b = true)
    (hfmt : useOutputAttributesFor c = false) (r : Route) : Ok (Bgp.exportRoute c s r) := by
  cases hpre : Bgp.preExport s r with
  | none => exact ⟨none, exportRoute_none hpre⟩
  | some pre =>
    obtain ⟨⟨acc, L⟩, habs⟩ := absBody_total c r.communities.contains (pvOf c r.network) b ht
    obtain ⟨o', _, _, hex⟩ := export_eq hw hfmt (pvOf_spec c r.network) habs hpre
    exact ⟨_, hex⟩

theorem importRoute_total {c : Configuration} {s : Bgp.Session} {name : String} {b : Body}
    (hpol : s.localEnd.af.importPolicy = some name) (hrm : rmBody c name = some b)
    (ht : bodyTotal c b = true) (hfmt : useOutputAttributesFor c = false) {r : Route}
    (hnh : r.nextHopIp?.isSome = true) : Ok (Bgp.importRoute c s r) := by
  cases hb : r.bgp with
  | none =>
    refine ⟨none, ?_⟩
    unfold Bgp.importRoute; simp [hb, pure, Except.pure]
  | some attrs =>
    obtain ⟨nh, hnh'⟩ := Option.isSome_iff_exists.mp hnh
    obtain ⟨⟨acc, L⟩, habs⟩ := absBody_total c r.communities.contains (pvOf c r.network) b ht
    obtain ⟨o', _, _, hix⟩ := import_eq hpol hrm hfmt (pvOf_spec c r.network) hb hnh' habs
    exact ⟨_, hix⟩

theorem aggregateRoutes_total {c : Configuration} {p : BgpProcess} (hagg : p.aggregates = #[])
    (cur : Array Route) (main : Rib) : Ok (Bgp.aggregateRoutes c p cur main) := by
  refine ok_of_triple ?_
  unfold Bgp.aggregateRoutes
  simp only [hagg]
  mvcgen
  invariants
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  all_goals simp_all


theorem exports_total {k : Router} {ks : RouterState} {s : Bgp.Session} {b : Body}
    (hw : wrapperBody k.config s.localEnd.af.exportPolicy = some b) (ht : bodyTotal k.config b = true)
    (hfmt : useOutputAttributesFor k.config = false) (hrib : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[]) :
    Ok (k.exports ks s) := by
  unfold Router.exports
  split
  · rename_i p _
    refine ok_bind ?_ fun pairs _ => ?_
    · unfold Router.exportPairs
      split
      · refine ok_bind (collect_ok fun r _ => ?_) fun fromRib _ => ?_
        · split
          · exact ok_bind (exportRoute_total hw ht hfmt r) fun _ _ => ok_pure _
          · exact ok_pure _
        · dsimp only
          simp only [hrib, ↓reduceIte]
          exact ok_bind (ok_pure _) fun _ _ => ok_pure _
      · exact ok_pure _
    refine ok_bind (collect_ok fun q _ => ?_) fun sent _ => ?_
    · simp only [hadd, Bool.false_eq_true, ↓reduceIte]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
    · rw [hgen]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
  · exact ok_pure _

/-- The checks for totality on one router. -/
def totalOk (v : Fin n) : Bool :=
  let r := routerAt network v
  r.addPathSessions.isEmpty &&
  (match r.bgp with
    | some p => [p.redistributionPolicy, p.independentNetworkPolicy].all fun o =>
        match o.bind r.config.routingPolicies.find? with
        | some pol => callOk r.config (defaultNames r.config) policyFuel false pol
        | none => true
    | none => true) &&
  r.bgpLinks.all (fun l => match network.routers[l.sender]? with
    | some k =>
      (match wrapperBody k.config l.session.reverse.localEnd.af.exportPolicy with
        | some b => bodyTotal k.config b
        | none => false) &&
      !useOutputAttributesFor k.config && k.config.exportBgpFromBgpRib &&
      (match l.session.localEnd.af.importPolicy with
        | some nm => (match rmBody r.config nm with
          | some b => bodyTotal r.config b
          | none => false)
        | none => false)
    | none => false) &&
  r.externalPeers.all (fun e => match e.2.localEnd.af.importPolicy with
    | some nm => (match rmBody r.config nm with
      | some b => bodyTotal r.config b
      | none => false)
    | none => false)

theorem totalOk_all : ((List.finRange n).all totalOk) = true := by native_decide


theorem totalOk_of (v : Fin n) : totalOk v = true := by
  have h := totalOk_all
  rw [List.all_eq_true] at h
  exact h v (List.mem_finRange v)

theorem bgpStep_total (v : Fin n) (X : Nat → RouterState) (old : RouterState) (oldMain : Rib)
    {input : Input} (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    Ok ((routerAt network v).bgpStep network.routers X old oldMain input) := by
  have F := rfacts v
  have T := totalOk_of v
  simp only [totalOk, Bool.and_eq_true, Array.all_eq_true', Array.isEmpty_iff] at T
  obtain ⟨⟨⟨_, hred⟩, hlinks⟩, hext⟩ := T
  obtain ⟨bp, hbp, hagg, _⟩ := F.bgp
  unfold Router.bgpStep
  rw [hbp]
  simp only []
  refine ok_bind (collect_ok ?_) fun _ _ => ?_
  · intro nm hnm
    obtain ⟨name, mech⟩ := nm
    simp only []
    cases hpol : name.bind (routerAt network v).config.routingPolicies.find? with
    | none => exact ok_pure _
    | some pol =>
      have hc : callOk (routerAt network v).config (defaultNames (routerAt network v).config)
          policyFuel false pol = true := by
        rw [hbp] at hred
        simp only [List.all_eq_true] at hred
        simp only [F.rib, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hnm
        rcases hnm with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have := hred bp.redistributionPolicy (by simp); rw [hpol] at this; exact this
        · have := hred bp.independentNetworkPolicy (by simp); rw [hpol] at this; exact this
      exact collect_ok fun x _ => ok_ret_toArray (redistribute_ok hc _ x)
  refine ok_bind ?_ fun _ _ => ?_
  · rw [F.ann]; exact ok_pure _
  refine ok_bind (collect_ok fun l hl => ?_) fun _ _ => ?_
  · have hl' := Array.mem_toList_iff.mp hl
    have hT := hlinks l hl'
    cases hk : network.routers[l.sender]? with
    | none => rw [hk] at hT; cases hT
    | some k =>
      rw [hk] at hT
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
      obtain ⟨⟨⟨hwT, hfk⟩, hribk⟩, himpT⟩ := hT
      simp only []
      have hsess := F.sess l hl'
      simp only [sessOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Array.isEmpty_iff] at hsess
      obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hadd⟩, hgen⟩ := hsess
      cases hwb : wrapperBody k.config l.session.reverse.localEnd.af.exportPolicy with
      | none => rw [hwb] at hwT; cases hwT
      | some bE =>
      rw [hwb] at hwT
      refine ok_bind (exports_total hwb hwT hfk hribk hadd hgen) fun xs hxs => ?_
      refine collect_ok fun x hx => ok_ret_toArray ?_
      cases hn : l.session.localEnd.af.importPolicy with
      | none => rw [hn] at himpT; cases himpT
      | some nm =>
      rw [hn] at himpT
      dsimp only at himpT
      cases hrb : rmBody (routerAt network v).config nm with
      | none => rw [hrb] at himpT; cases himpT
      | some bI =>
      rw [hrb] at himpT
      exact importRoute_total hn hrb himpT F.fmt
        (exports_nextHop hxs hadd x (Array.mem_toList_iff.mp hx))
  refine ok_bind (collect_ok ?_) fun _ _ => ?_
  · intro a ha
    obtain ⟨ip, x⟩ := a
    have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
    simp only []
    split
    · exact ok_pure _
    · rename_i ip' s hfind
      have hem := Array.mem_of_find?_eq_some hfind
      have hT := hext _ hem
      simp only [] at hT
      cases hn : s.localEnd.af.importPolicy with
      | none => rw [hn] at hT; cases hT
      | some nm =>
      rw [hn] at hT
      dsimp only at hT
      cases hrb : rmBody (routerAt network v).config nm with
      | none => rw [hrb] at hT; cases hT
      | some bI =>
      rw [hrb] at hT
      exact ok_ret_toArray (importRoute_total hn hrb hT F.fmt hx)
  refine ok_bind (aggregateRoutes_total hagg _ _) fun _ _ => ?_
  exact ⟨_, rfl⟩


theorem step_total (v : Fin n) (X : Nat → RouterState) {input : Input}
    (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    Ok ((routerAt network v).step network.routers X input) := by
  have F := rfacts v
  have T := totalOk_of v
  simp only [totalOk, Bool.and_eq_true, Array.isEmpty_iff] at T
  have hnoadd := T.1.1.1
  unfold Router.step
  refine ok_bind (by simp only [Router.ospfStep, F.ospf]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by unfold Router.isisStep; rw [F.isis]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (bgpStep_total v X _ _ hin) fun _ _ => ?_
  refine ok_bind (by unfold Router.activeStatics; rw [F.stat]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by unfold Router.generated; simp [F.gens]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by rw [hnoadd]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind ?_ fun _ _ => ok_pure _
  rename_i hcol
  rw [hnoadd] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

end FatTree.Exits.K20.Trial
