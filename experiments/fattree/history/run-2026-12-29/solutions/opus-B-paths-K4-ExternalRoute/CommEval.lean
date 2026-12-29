import experiments.fattree.runs.trial.Xfer

/-! # Community lists that test one community -/

namespace FatTree.Paths.K4.CommEval
open LeanBatfish LeanBatfish.Policy

def isHas (e : CommunitySetMatchExpr) (c : Community) : Bool :=
  match e with
  | .hasCommunity (.is c') => c' == c
  | _ => false

theorem eval_has {cfg : Configuration} {n : String} {e : CommunitySetMatchExpr} {c : Community}
    (hf : cfg.communitySetMatchExprs.find? n = some e) (he : isHas e c = true) (ctx : CommunityContext)
    (hc : ctx.config = cfg) (C : CommunitySet) :
    (CommunitySetMatchExpr.reference n).eval ctx policyFuel C = .ok (C.contains c) := by
  have hfuel : policyFuel = 253 + 1 + 1 + 1 := rfl
  generalize 253 = k at hfuel
  rw [hfuel]
  cases e with
  | hasCommunity m =>
    cases m with
    | is c' =>
      simp only [isHas, beq_iff_eq] at he
      subst he
      simp only [CommunitySetMatchExpr.eval, hc, hf, CommunityMatchExpr.eval]
      rw [Array.anyM_pure]
      simp only [CommunitySet.contains, Array.contains, pure, Except.pure, Except.ok.injEq]
      congr 1
      funext x
      exact Bool.beq_comm
    | _ => simp [isHas] at he
  | _ => simp [isHas] at he


open FatTree.Paths.K4.Ana FatTree.Paths.K4.Xfer

/-- **A route a policy rejects on every path does not get through an export.** -/
theorem export_rejected {cu : Configuration} {S : Bgp.Session} {r e : Route} {O : Oracle} {K : List Community}
    {pe : RoutingPolicy} {L : List Result} (hpe : cu.routingPolicies.find? S.localEnd.af.exportPolicy = some pe)
    (hA : aCall cu O K policyFuel pe = some L) (hall : L.all (fun r => !r.value) = true)
    (hO : OracleOk O (Bgp.policyContext cu S .out r)) (hU : useOutputAttributesFor cu = false)
    (h : Bgp.exportRoute cu S r = .ok (some e)) : False := by
  obtain ⟨pre, pe', o, hpre, hpe', ho, hacc, _⟩ := export_parts h
  rw [hpe] at hpe'; cases hpe'
  obtain ⟨_, _, hc, _, _, _, _⟩ := pre_facts hpre
  obtain ⟨r1, hr1, hv, _, _⟩ := process_res (ctx := Bgp.policyContext cu S .out r) (O := O) (K := K)
    (by simp [Bgp.policyContext, hA]) hO (by simp [Bgp.policyContext, hU]) (by simp [Bgp.policyContext])
    (by simp [Bgp.policyContext, hc]) ho
  simp only [Bgp.policyContext, hA, Option.getD_some] at hr1
  have := List.all_eq_true.mp hall r1 hr1
  rw [hacc] at hv
  simp [← hv] at this

theorem import_rejected {cv : Configuration} {s : Bgp.Session} {e z : Route} {O : Oracle} {K : List Community}
    {pol : RoutingPolicy} {L : List Result}
    (hpol : s.localEnd.af.importPolicy.bind cv.routingPolicies.find? = some pol)
    (hA : aCall cv O K policyFuel pol = some L) (hall : L.all (fun r => !r.value) = true)
    (hO : OracleOk O (Bgp.policyContext cv s .in e)) (hU : useOutputAttributesFor cv = false)
    (h : Bgp.importRoute cv s e = .ok (some z)) : False := by
  obtain ⟨attrs, nhip, hattrs, _, _, himp⟩ := import_parts h
  rcases himp with ⟨h0, _⟩ | ⟨pol', o, hpol', ho, hacc, _⟩
  · rw [hpol] at h0; cases h0
  rw [hpol] at hpol'; cases hpol'
  obtain ⟨r1, hr1, hv, _, _⟩ := process_res (ctx := Bgp.policyContext cv s .in e) (O := O) (K := K)
    (by simp [Bgp.policyContext, hA]) hO (by simp [Bgp.policyContext, hU]) (by simp [Bgp.policyContext])
    (by simp [Bgp.policyContext, importBase, Route.communities, hattrs]) ho
  simp only [Bgp.policyContext, hA, Option.getD_some] at hr1
  have := List.all_eq_true.mp hall r1 hr1
  rw [hacc] at hv
  simp [← hv] at this

/-- The oracle that knows a route carries `65000:1`. -/
def OD : Oracle := ⟨fun _ => none, fun n => if n == "DOWN" then some true else none, fun _ => none⟩

theorem OD_ok {ctx : Context} {e : CommunitySetMatchExpr}
    (hf : ctx.config.communitySetMatchExprs.find? "DOWN" = some e) (he : isHas e downTag = true)
    (hd : ctx.original.communities.contains downTag = true) : OracleOk OD ctx := by
  refine ⟨by simp [OD], ?_, by simp [OD]⟩
  intro n b hn
  simp only [OD] at hn
  split at hn
  · rename_i h
    simp only [beq_iff_eq] at h
    subst h
    cases hn
    rw [eval_has hf he _ rfl, hd]
  · cases hn

end FatTree.Paths.K4.CommEval
