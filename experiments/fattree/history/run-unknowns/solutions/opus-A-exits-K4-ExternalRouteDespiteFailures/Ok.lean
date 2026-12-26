import experiments.fattree.runs.trial.Sound3

/-!
# Route maps that never fail

`okCall` checks a route map built from the constructs of `Abs.lean` (community-set ACLs
included, which the library's `callOk` does not support); `process_ok'` proves that such a
policy never fails, on any route.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Policy

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

def okCsm (cfg : Configuration) : Nat → CommunitySetMatchExpr → Bool
  | _ + 2, .hasCommunity (.is _) => true
  | f + 1, .reference name =>
    match cfg.communitySetMatchExprs.find? name with
    | some e => okCsm cfg f e
    | none => false
  | f + 1, .acl lines => lines.toList.all fun x => okCsm cfg f x.2
  | _, _ => false

theorem acl_ok (ctx : CommunityContext) (f : Nat) (s : CommunitySet)
    (g : CommunitySetMatchExpr → Bool)
    (hg : ∀ e, g e = true → ∃ b, CommunitySetMatchExpr.eval ctx f e s = .ok b) :
    ∀ (l : List (LineAction × CommunitySetMatchExpr)), (l.all fun x => g x.2) = true →
      ∃ v, CommunitySetMatchExpr.eval ctx (f + 1) (.acl l.toArray) s = .ok v := by
  intro l
  induction l with
  | nil => intro _; exact ⟨false, rfl⟩
  | cons x rest ih =>
    intro h
    obtain ⟨act, e⟩ := x
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨b, hb⟩ := hg e h.1
    have ih' := ih h.2
    simp only [CommunitySetMatchExpr.eval] at ih' ⊢
    rw [← Array.forIn_toList] at ih' ⊢
    cases b with
    | true => simp [List.forIn_cons, hb, bind, Except.bind, pure, Except.pure]
    | false =>
      obtain ⟨v, hv⟩ := ih'
      simp only [List.toList_toArray, List.forIn_cons, hb] at hv ⊢
      exact ⟨v, by simpa [bind, Except.bind, pure, Except.pure] using hv⟩

theorem okCsm_sound (cfg : Configuration) (ctx : CommunityContext) (s : CommunitySet)
    (hc : ctx.config = cfg) :
    ∀ fuel me, okCsm cfg fuel me = true → ∃ v, CommunitySetMatchExpr.eval ctx fuel me s = .ok v := by
  intro fuel
  induction fuel with
  | zero => intro me h; simp [okCsm] at h
  | succ f ih =>
    intro me h
    match f, me with
    | f + 1, .hasCommunity (.is c) =>
      simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval]
      rw [Array.anyM_pure]; exact ⟨_, rfl⟩
    | 0, .hasCommunity (.is c) => simp [okCsm] at h
    | f, .reference name =>
      simp only [okCsm] at h
      simp only [CommunitySetMatchExpr.eval, hc]
      split at h
      · rename_i e he; rw [he]; exact ih e h
      · cases h
    | f, .acl lines =>
      simp only [okCsm] at h
      exact acl_ok ctx f s (okCsm cfg f) (fun e he => ih e he) lines.toList h
    | f, .hasCommunity (.inSet _) | f, .hasCommunity (.matchAll _) | f, .hasCommunity (.matchAny _)
    | f, .hasCommunity (.not _) | f, .hasCommunity (.regex _ _) | f, .hasCommunity (.reference _)
    | f, .hasCommunity .allStandard | f, .hasCommunity .allExtended | f, .hasCommunity .allLarge
    | f, .hasCommunity (.acl _) | f, .hasCommunity (.standardHigh _)
    | f, .hasCommunity (.standardLow _) | f, .hasCommunity .routeTargetExtended
    | f, .hasCommunity .siteOfOriginExtended | f, .hasCommunity .vpnDistinguisherExtended
    | f, .hasCommunity (.opaqueExtended _ _) | f, .hasCommunity (.extendedGlobalAdmin _)
    | f, .hasCommunity (.extendedGlobalAdminHigh _) | f, .hasCommunity (.extendedGlobalAdminLow _)
    | f, .hasCommunity (.extendedLocalAdmin _)
    | f, .hasSize _ | f, .matchAll _ | f, .matchAny _ | f, .not _ | f, .regex _ _ =>
      cases f <;> simp [okCsm] at h

def okStatic : StaticStatementType → Bool
  | .exitAccept | .exitReject | .returnTrue | .returnFalse | .returnLocalDefaultAction => true
  | _ => false

mutual

def okAll (cfg : Configuration) : Nat → Array Statement → Bool
  | 0, _ => false
  | f + 1, stmts => stmts.toList.all (okExec cfg f)

def okCall (cfg : Configuration) : Nat → RoutingPolicy → Bool
  | 0, _ => false
  | f + 1, p => p.statements.toList.all (okExec cfg f)

def okExec (cfg : Configuration) : Nat → Statement → Bool
  | 0, _ => false
  | f + 1, st =>
    match st with
    | .static t => okStatic t
    | .ifThen g ts fs => okEval cfg f g && okAll cfg f ts && okAll cfg f fs
    | .traceable inner => okAll cfg f inner
    | .setLocalPreference (.literal _) => true
    | .setMetric (.literal _) => true
    | .setCommunities e => (unionLit? e).isSome
    | _ => false

def okEval (cfg : Configuration) : Nat → BooleanExpr → Bool
  | 0, _ => false
  | f + 1, e =>
    match e with
    | .static .true => true
    | .static .false => true
    | .call name =>
      match cfg.routingPolicies.find? name with
      | some p => okCall cfg f p
      | none => false
    | .conjunction es => es.toList.all (okEval cfg f)
    | .matchCommunities .input me => okCsm cfg policyFuel me
    | .matchPrefixSet (.named name) => (cfg.routeFilterLists.find? name).isSome
    | _ => false

end

end FatTree.Exits.K4.Trial
