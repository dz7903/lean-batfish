import LeanBatfishLib

/-!
# Policies that never fail, with community ACLs

A copy of `LeanBatfishLib.Lemmas.Policy.NoFailure` (from `csmOkX` on) whose check also accepts
community-set ACLs (`CommunitySetMatchExpr.acl`), which the semantics evaluates without failing
when each line does. Names carry the suffix `X`.
-/

namespace LeanBatfish.Policy

open Std.Do


set_option linter.deprecated.syntax false

/-- A community set match expression that cannot fail. -/
def csmOkX (c : Configuration) : Nat → CommunitySetMatchExpr → Bool
  | 0, _ => false
  | f + 1, e => match e with
    | .hasCommunity m => cmOk c f m
    | .hasSize _ => true
    | .matchAll es | .matchAny es => es.all (csmOkX c f)
    | .not e => csmOkX c f e
    | .regex _ re => regexOk re
    | .reference name =>
      match c.communitySetMatchExprs.find? name with
      | some e => csmOkX c f e
      | none => false
    | .acl lines => lines.all fun l => csmOkX c f l.2

theorem csm_okX (c : Configuration) : ∀ f e (ctx : CommunityContext) s, ctx.config = c →
    csmOkX c f e = true → Ok (CommunitySetMatchExpr.eval ctx f e s) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ h; simp [csmOkX] at h
  | succ f ih =>
    intro e ctx s hc h
    cases e <;> simp only [csmOkX, Bool.false_eq_true] at h <;>
      simp only [CommunitySetMatchExpr.eval]
    all_goals first
      | exact ok_pure _
      | exact ok_anyM fun y _ => (community_ok c f).1 _ ctx y hc h
      | exact ok_allM fun y hy => ih y ctx s hc (by simp only [Array.all_eq_true'] at h; exact h y hy)
      | exact ok_anyM fun y hy => ih y ctx s hc (by simp only [Array.all_eq_true'] at h; exact h y hy)
      | exact ok_bind (ih _ ctx s hc h) fun _ _ => ok_pure _
      | exact regexFind_ok h _
      | skip
    · rw [hc]
      split at h
      · rename_i e' he'; rw [he']; exact ih e' ctx s hc h
      · cases h
    · rename_i lines
      simp only [Array.all_eq_true'] at h
      rw [← Array.forIn_toList]
      refine ok_bind (ok_list_forIn (fun line hline b => ?_) _) fun r _ => ?_
      · obtain ⟨action, e⟩ := line
        refine ok_bind (ih e ctx s hc (h _ (Array.mem_toList_iff.mp hline))) fun a _ => ?_
        cases a <;> exact ok_pure _
      · split <;> exact ok_pure _

mutual

/-- Statements (`execAll`) that cannot fail; `d` says a default policy is set. -/
def stmtsOkX (c : Configuration) (D : Array String) : Nat → Bool → Array Statement → Bool
  | 0, _, _ => false
  | f + 1, d, stmts => seqOk (execOkX c D f) d stmts.toList

/-- A policy call (`callPolicy`) that cannot fail. -/
def callOkX (c : Configuration) (D : Array String) : Nat → Bool → RoutingPolicy → Bool
  | 0, _, _ => false
  | f + 1, d, p => seqOk (execOkX c D f) d p.statements.toList

/-- A statement that cannot fail. -/
def execOkX (c : Configuration) (D : Array String) : Nat → Bool → Statement → Bool
  | 0, _, _ => false
  | f + 1, d, st => match st with
    | .static t => staticOk t
    | .ifThen g ts fs => evalOkX c D f d g && stmtsOkX c D f d ts && stmtsOkX c D f d fs
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => callOkX c D f d p
      | none => true
    | .comment => true
    | .setDefaultPolicy name => D.contains name
    | .setLocalPreference e | .setMetric e | .setTag e | .setDefaultTag e => longOk e
    | .setWeight _ | .setOrigin _ | .setAdministrativeCost _ | .setOspfMetricType _ => true
    | .setNextHop e => nextHopOk e
    | .setCommunities e => csOk c policyFuel e
    | .prependAsPath e | .excludeAsPath e => asListOk e
    | .traceable inner => stmtsOkX c D f d inner

/-- A boolean expression that cannot fail. -/
def evalOkX (c : Configuration) (D : Array String) : Nat → Bool → BooleanExpr → Bool
  | 0, _, _ => false
  | f + 1, d, e => match e with
    | .static _ => true
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => callOkX c D f d p
      | none => true
    | .conjunction es | .disjunction es => es.all (evalOkX c D f d)
    | .not e => evalOkX c D f d e
    | .conjunctionChain subs | .firstMatchChain subs =>
      subs.all (evalOkX c D f d) && defaultOkX c D f d
    | .withEnvironment .. => false
    | .matchTag _ e | .matchLocalPreference _ e => longOk e
    | .matchMetric .. => false
    | .matchCommunities se me => csOk c policyFuel se && csmOkX c policyFuel me
    | .matchAsPath pe me => (match pe with | .input => true | _ => false) && apmOk c policyFuel me
    | .legacyMatchAsPath name =>
      match c.asPathAccessLists.find? name with
      | some l => aplOk l
      | none => true
    | _ => true

/-- Calling the default policy (`callDefaultPolicy`) cannot fail: one is set, and every policy
of `D` can be called. -/
def defaultOkX (c : Configuration) (D : Array String) : Nat → Bool → Bool
  | 0, _ => false
  | f + 1, d => d && D.all fun n => evalOkX c D f d (.call n)

end
/-- **Checked policies never fail.** By induction on the fuel, for every part of the
interpreter: from a state where `Good` holds, a checked part runs without failing and keeps
`Good` (after a `SetDefaultPolicy`, knowing a default policy is set). -/
theorem ok_soundX (c : Configuration) (D : Array String) : ∀ fuel,
    (∀ d stmts, ⦃fun ctx s => ⌜Good c D d ctx s ∧ stmtsOkX c D fuel d stmts = true⌝⦄
      execAll fuel stmts ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄) ∧
    (∀ d p, ⦃fun ctx s => ⌜Good c D d ctx s ∧ callOkX c D fuel d p = true⌝⦄
      callPolicy fuel p ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄) ∧
    (∀ d st, ⦃fun ctx s => ⌜Good c D d ctx s ∧ execOkX c D fuel d st = true⌝⦄
      exec fuel st ⦃⇓ _ ctx s => ⌜Good c D (d || setsDefault st) ctx s⌝⦄) ∧
    (∀ d e, ⦃fun ctx s => ⌜Good c D d ctx s ∧ evalOkX c D fuel d e = true⌝⦄
      eval fuel e ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄) ∧
    (∀ d, ⦃fun ctx s => ⌜Good c D d ctx s ∧ defaultOkX c D fuel d = true⌝⦄
      callDefaultPolicy fuel ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval, callDefaultPolicy] <;>
      simp_all [stmtsOkX, callOkX, execOkX, evalOkX, defaultOkX]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval, hDef⟩ := ih
    refine ⟨fun d stmts => ?_, fun d p => ?_, fun d st => ?_, fun d e => ?_, fun d => ?_⟩
    · -- Statements in order: the default policy is set after a `SetDefaultPolicy`.
      mvcgen [execAll]
      invariants
      · Invariant.withEarlyReturnNewDo
          (onContinue := fun cur _ ctx s => ⌜Good c D (d || cur.prefix.any setsDefault) ctx s ∧
            seqOk (execOkX c D fuel) (d || cur.prefix.any setsDefault) cur.suffix = true⌝)
          (onReturn := fun _ _ ctx s => ⌜Good c D d ctx s⌝)
          (onExcept := ExceptConds.false)
      case vc1.step pref cur suff _ _ _ _ hinv =>
        rcases hinv with ⟨_, hg, hseq⟩ | ⟨_, _, hnil, _⟩
        · simp only [seqOk, Bool.and_eq_true] at hseq
          refine wp_apply (hExec (d || pref.any setsDefault) cur) (fun a ctx s hq => ?_) ⟨hg, hseq.1⟩
          simp only []
          split
          · simp [WP.pure]
            exact hq.weaken (by simp_all)
          · simp only [WP.pure]
            refine Or.inl ⟨by simp, ?_, ?_⟩
            · exact hq.weaken (by simp [List.any_append, or_assoc])
            · simpa [List.any_append, Bool.or_assoc] using hseq.2
        · cases hnil
      next h =>
        exact Or.inl ⟨trivial, by simpa using h.1, by simpa [stmtsOkX] using h.2⟩
      all_goals
        rename_i h
        rcases h with ⟨_, hg, _⟩ | ⟨_, _, _, hg⟩
        · exact hg.weaken (by simp_all)
        · exact hg
    · -- A policy's statements, the same way.
      mvcgen [callPolicy]
      invariants
      · Invariant.withEarlyReturnNewDo
          (onContinue := fun cur _ ctx s => ⌜Good c D (d || cur.prefix.any setsDefault) ctx s ∧
            seqOk (execOkX c D fuel) (d || cur.prefix.any setsDefault) cur.suffix = true⌝)
          (onReturn := fun _ _ ctx s => ⌜Good c D d ctx s⌝)
          (onExcept := ExceptConds.false)
      case vc1.step pref cur suff _ _ _ _ hinv =>
        rcases hinv with ⟨_, hg, hseq⟩ | ⟨_, _, hnil, _⟩
        · simp only [seqOk, Bool.and_eq_true] at hseq
          refine wp_apply (hExec (d || pref.any setsDefault) cur) (fun a ctx s hq => ?_) ⟨hg, hseq.1⟩
          simp only []
          split
          · simp [WP.pure]
            exact hq.weaken (by simp_all)
          · split
            · simp [WP.pure]
              exact hq.weaken (by simp_all)
            · simp only [WP.pure]
              refine Or.inl ⟨by simp, ?_, ?_⟩
              · exact hq.weaken (by simp [List.any_append, or_assoc])
              · simpa [List.any_append, Bool.or_assoc] using hseq.2
        · cases hnil
      next h =>
        exact Or.inl ⟨trivial, by simpa using h.1, by simpa [callOkX] using h.2⟩
      all_goals
        rename_i h
        rcases h with ⟨_, hg, _⟩ | ⟨_, _, _, hg⟩
        · exact hg.weaken (by simp_all)
        · exact hg
    · -- Each statement.
      have hLong : ∀ e, ⦃fun ctx s => ⌜Good c D d ctx s ∧ longOk e = true⌝⦄ evalLong e
          ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄ := fun e ctx s h => evalLong_ok h.2 ctx s h.1
      have hAsList : ∀ e, ⦃fun ctx s => ⌜Good c D d ctx s ∧ asListOk e = true⌝⦄ evalAsList e
          ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄ := fun e ctx s h =>
        evalAsList_ok (fun ctx s => Good c D d ctx s) h.2 ctx s h.1
      have hNextHop : ∀ e, ⦃fun ctx s => ⌜Good c D d ctx s ∧ nextHopOk e = true⌝⦄ evalNextHop e
          ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄ := fun e ctx s h =>
        evalNextHop_ok (fun ctx s => Good c D d ctx s) h.2 ctx s h.1
      have hAdmin := evalAdmin_ok (fun ctx s => Good c D d ctx s)
      have hLift : ∀ {α : Type} (x : EvalM α), ⦃fun ctx s => ⌜Good c D d ctx s ∧ Ok x⌝⦄
          liftEval x ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄ := fun x => liftEval_spec _ x
      cases st
      case static t =>
        clear hLong hAsList hNextHop hAdmin hLift hAll hCall hExec hEval hDef
        cases t <;> mvcgen [exec, staticStatement, startWritingIntermediate]
        all_goals (try simp only [setsDefault, Bool.or_false])
        all_goals first
          | good
          | simp_all [execOkX, staticOk]
      all_goals mvcgen [exec, write, writeBgp, lookupPolicy, hEval, hAll, hCall, hLong, hAsList,
        hNextHop, hAdmin, hLift, communityContext, readCommunities, intermediate]
      all_goals clear hLong hAsList hNextHop hAdmin hLift hAll hCall hExec hEval hDef
      all_goals (try simp only [setsDefault, Bool.or_false])
      all_goals first
        | good
        | (refine ⟨by good, ?_⟩; simp_all [execOkX]; done)
        | (exfalso; have hg := ‹Good _ _ _ _ _ ∧ _›.1.2.1; simp_all; done)
        | (refine ⟨by good, ?_⟩; split <;> simp_all [execOkX]; done)
        | (have hg := ‹Good _ _ _ _ _ ∧ _›
           exact ⟨by good, (community_ok c _).2 _ _ hg.1.1 (by simpa [execOkX] using hg.2)⟩)
        | (have hg := ‹Good _ _ _ _ _ ∧ _›
           obtain ⟨⟨h1, h2, _, _⟩, hc⟩ := hg
           simp only [execOkX, Array.contains_iff_mem] at hc
           refine ⟨h1, h2, fun n hn => ?_, fun _ => rfl⟩
           have : n = _ := (Option.some.inj hn).symm
           subst this; exact hc)
    · -- Each boolean expression: `d` does not change inside one.
      have hLong : ∀ e, ⦃fun ctx s => ⌜Good c D d ctx s ∧ longOk e = true⌝⦄ evalLong e
          ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄ := fun e ctx s h => evalLong_ok h.2 ctx s h.1
      have hLift : ∀ {α : Type} (x : EvalM α), ⦃fun ctx s => ⌜Good c D d ctx s ∧ Ok x⌝⦄
          liftEval x ⦃⇓ _ ctx s => ⌜Good c D d ctx s⌝⦄ := fun x => liftEval_spec _ x
      have hE := hEval d
      have hD := hDef d
      have hC := hCall d
      clear hAll hExec hEval hDef hCall
      cases e
      case conjunction es | disjunction es =>
        mvcgen [eval, hE]
        invariants
        · Invariant.withEarlyReturnNewDo
            (onContinue := fun _ _ ctx s => ⌜Good c D d ctx s⌝)
            (onReturn := fun _ _ ctx s => ⌜Good c D d ctx s⌝)
            (onExcept := ExceptConds.false)
        all_goals clear hLong hLift hE hD hC
        all_goals first
          | good
          | exact Or.inl ⟨trivial, by good⟩
          | exact Or.inr ⟨_, rfl, trivial, by good⟩
          | (rcases ‹_ ∨ _› with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact h)
          | (rcases ‹_ ∨ _› with ⟨_, h⟩ | ⟨_, _, _, h⟩
             all_goals refine ⟨h, ?_⟩
             all_goals have hc := ‹Good _ _ _ _ _ ∧ _›.2
             all_goals simp only [evalOkX, Bool.and_eq_true] at hc
             all_goals exact hc.2)
          | (rcases ‹_ ∨ _› with ⟨_, hg⟩ | ⟨_, _, hnil, _⟩
             · refine ⟨hg, ?_⟩
               have hc := ‹Good _ _ _ _ _ ∧ _›.2
               simp only [evalOkX, Bool.and_eq_true, Array.all_eq_true'] at hc
               have hmem : _ ∈ _ := Array.mem_toList_iff.mp (‹Array.toList _ = _ ++ _ :: _› ▸
                 List.mem_append_right _ List.mem_cons_self)
               first | exact hc _ hmem | exact hc.1 _ hmem
             · cases hnil)
      case conjunctionChain subs | firstMatchChain subs =>
        mvcgen [eval, hE, hD]
        invariants
        · Invariant.withEarlyReturnNewDo
            (onContinue := fun _ _ ctx s => ⌜Good c D d ctx s⌝)
            (onReturn := fun _ _ ctx s => ⌜Good c D d ctx s⌝)
            (onExcept := ExceptConds.false)
        all_goals clear hLong hLift hE hD hC
        all_goals first
          | good
          | exact Or.inl ⟨trivial, by good⟩
          | exact Or.inr ⟨_, rfl, trivial, by good⟩
          | (rcases ‹_ ∨ _› with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact h)
          | (rcases ‹_ ∨ _› with ⟨_, h⟩ | ⟨_, _, _, h⟩
             all_goals refine ⟨h, ?_⟩
             all_goals have hc := ‹Good _ _ _ _ _ ∧ _›.2
             all_goals simp only [evalOkX, Bool.and_eq_true] at hc
             all_goals exact hc.2)
          | (rcases ‹_ ∨ _› with ⟨_, hg⟩ | ⟨_, _, hnil, _⟩
             · refine ⟨hg, ?_⟩
               have hc := ‹Good _ _ _ _ _ ∧ _›.2
               simp only [evalOkX, Bool.and_eq_true, Array.all_eq_true'] at hc
               have hmem : _ ∈ _ := Array.mem_toList_iff.mp (‹Array.toList _ = _ ++ _ :: _› ▸
                 List.mem_append_right _ List.mem_cons_self)
               first | exact hc _ hmem | exact hc.1 _ hmem
             · cases hnil)
      case withEnvironment | matchMetric =>
        intro ctx s ⟨_, h⟩; simp [evalOkX] at h
      case legacyMatchAsPath name =>
        intro ctx s ⟨hg, h⟩
        have hc : ctx.config = c := hg.1
        simp only [evalOkX] at h
        cases hl : c.asPathAccessLists.find? name with
        | none =>
          mvcgen [eval, intermediate]
          all_goals first
            | good
            | (exfalso; simp_all; done)
        | some l =>
          rw [hl] at h
          have hp : ∀ p, Ok (l.permits p) := permits_ok h
          mvcgen [eval, intermediate, hLift]
          all_goals first
            | good
            | (exfalso; simp_all; done)
            | exact ⟨by good, by simp_all⟩
            | (refine ⟨by good, ?_⟩; simp only [hc, hl, Option.some.injEq] at *; subst_vars; exact hp _)
      all_goals mvcgen [eval, hE, hC, hLong, hLift, lookupPolicy, communityContext, readCommunities,
        readTag, readLocalPreference, readAsPath, intermediate]
      all_goals clear hLong hLift hE hD hC
      all_goals first
        | good
        | (refine ⟨by good, ?_⟩; simp_all [evalOkX]; done)
        | (exfalso; have hg := ‹Good _ _ _ _ _ ∧ _›.1.2.1; simp_all; done)
        | (have hg := ‹Good _ _ _ _ _ ∧ _›
           simp only [evalOkX, Bool.and_eq_true] at hg
           first
             | exact ⟨by good, (community_ok c _).2 _ _ hg.1.1 hg.2.1⟩
             | exact ⟨by good, csm_okX c _ _ _ _ hg.1.1 hg.2.2⟩
             | exact ⟨by good, asPathInput_ok hg.2.1⟩
             | exact ⟨by good, by simp +zetaDelta only [hg.1.1]; exact apm_ok c _ _ _ hg.2.2⟩)
    · -- The default policy is set and is one of `D`.
      mvcgen [callDefaultPolicy, hEval]
      · rename_i h hnone
        simp only [defaultOkX, Bool.and_eq_true] at h
        have := h.1.2.2.2 h.2.1
        rw [hnone] at this; cases this
      · rename_i h name hname
        refine ⟨h.1, ?_⟩
        have hD := h.1.2.2.1 name hname
        simp only [defaultOkX, Bool.and_eq_true, Array.all_eq_true'] at h
        exact h.2.2 name hD

/-- **A checked policy never fails**, whatever the route it runs on: if `callOkX` accepts the
policy in its configuration, with the default policies `D`, processing any route succeeds. -/
theorem process_okX {ctx : Context} {policy : RoutingPolicy} {output : Route} {D : Array String}
    (h : callOkX ctx.config D policyFuel false policy = true) : Ok (process ctx policy output) := by
  obtain ⟨r, s', hrun, _⟩ := triple_ok ((ok_soundX ctx.config D policyFuel).2.1 false policy)
    (ctx := ctx) (s := { output })
    ⟨And.intro rfl (And.intro rfl (And.intro (fun n hn => by simp at hn) (fun h => by simp at h))), h⟩
  exact ⟨_, by simp only [process, bind, Except.bind, hrun, pure, Except.pure]; rfl⟩

end LeanBatfish.Policy
