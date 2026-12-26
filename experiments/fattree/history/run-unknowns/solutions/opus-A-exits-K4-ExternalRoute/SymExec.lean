import experiments.fattree.runs.trial.SymLoops

/-! # Soundness of the symbolic evaluator: statements, expressions, and `process` -/
namespace FatTreeProof
open LeanBatfish LeanBatfish.Policy Std.Do
set_option linter.deprecated.syntax false

theorem symExec_ifThen {K : Know} {fuel : Nat} {gd : BooleanExpr} {ts fs : Array Statement}
    {r' : Result} {ws : List W} (h : symExec K (fuel + 1) (.ifThen gd ts fs) = some (r', ws)) :
    ∃ gr ws1, symEval K fuel gd = some (gr, ws1) ∧
      ((gr.exit = true ∧ r' = gr ∧ ws = ws1) ∨
       (gr.exit = false ∧ ∃ ro ws2, symAll K fuel (if gr.value then ts else fs) = some (ro, ws2) ∧
          ws = ws1 ++ ws2 ∧ r' = ro.getD { fallThrough := true })) := by
  simp only [symExec] at h
  cases he : symEval K fuel gd with
  | none => simp [he] at h
  | some p =>
    obtain ⟨gr, ws1⟩ := p
    simp only [he, Option.bind_eq_bind, Option.bind_some] at h
    refine ⟨gr, ws1, rfl, ?_⟩
    by_cases hx : gr.exit = true
    · simp [hx] at h; exact Or.inl ⟨hx, h.1.symm, h.2.symm⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      right
      refine ⟨by simpa using hx, ?_⟩
      cases ha : symAll K fuel (if gr.value = true then ts else fs) with
      | none => simp [ha] at h
      | some q =>
        obtain ⟨ro, ws2⟩ := q
        simp only [ha, Option.bind_some] at h
        refine ⟨ro, ws2, rfl, ?_⟩
        cases ro <;> simp at h <;> exact ⟨h.2.symm, h.1.symm⟩

theorem exec_ifThen (K : Know) (fuel : Nat)
    (hAll : ∀ stmts (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ execAll fuel stmts
      ⦃⇓? r ctx s => ⌜Post K (symAll K fuel stmts) g r ctx s⌝⦄)
    (hEval : ∀ e (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ eval fuel e
      ⦃⇓? r ctx s => ⌜Post K (symEval K fuel e) g r ctx s⌝⦄)
    (gd : BooleanExpr) (ts fs : Array Statement) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec (fuel + 1) (.ifThen gd ts fs)
      ⦃⇓? r ctx s => ⌜Post K (symExec K (fuel + 1) (.ifThen gd ts fs)) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [exec, hEval, hAll]
  case vc4.g => rename_i ctx s _; exact ⟨s.output, orig, ok && Clean s⟩
  case vc3.post.success.isTrue =>
    rename_i r hx _ _ he
    refine ⟨he.1, he.2.1, fun hok r' ws hsym => ?_⟩
    obtain ⟨gr, ws1, hg, hcase⟩ := symExec_ifThen hsym
    obtain ⟨rfl, hc, hout⟩ := he.2.2 hok gr ws1 hg
    rcases hcase with ⟨_, rfl, rfl⟩ | ⟨hx', _⟩
    · exact ⟨rfl, hc, hout⟩
    · rw [hx] at hx'; cases hx'
  case vc5.post.success.isFalse.pre =>
    rename_i he
    exact ⟨he.1, he.2.1, fun hok => ⟨by simp at hok; exact hok.2, rfl⟩⟩
  case vc6.post.success.isFalse.post.success.h_1 =>
    rename_i r hx _ _ he ro r1 hro _ _ ha
    refine ⟨ha.1, ha.2.1, fun hok r' ws hsym => ?_⟩
    obtain ⟨gr, ws1, hg, hcase⟩ := symExec_ifThen hsym
    obtain ⟨rfl, hc, hout⟩ := he.2.2 hok gr ws1 hg
    rcases hcase with ⟨hx', _⟩ | ⟨_, ro', ws2, hall, rfl, rfl⟩
    · exact absurd hx' hx
    · obtain ⟨rfl, hc', hout'⟩ := ha.2.2 (by simp at hok; simp [hok, hc]) ro' ws2 hall
      subst hro
      refine ⟨rfl, hc', ?_⟩
      rw [hout', applyWs_append]; simp [hout]
  case vc7.post.success.isFalse.post.success.h_2 =>
    rename_i r hx _ _ he ro hro _ _ ha
    refine ⟨ha.1, ha.2.1, fun hok r' ws hsym => ?_⟩
    obtain ⟨gr, ws1, hg, hcase⟩ := symExec_ifThen hsym
    obtain ⟨rfl, hc, hout⟩ := he.2.2 hok gr ws1 hg
    rcases hcase with ⟨hx', _⟩ | ⟨_, ro', ws2, hall, rfl, rfl⟩
    · exact absurd hx' hx
    · obtain ⟨rfl, hc', hout'⟩ := ha.2.2 (by simp at hok; simp [hok, hc]) ro' ws2 hall
      subst hro
      refine ⟨rfl, hc', ?_⟩
      rw [hout', applyWs_append]; simp [hout]

theorem exec_traceable (K : Know) (fuel : Nat)
    (hAll : ∀ stmts (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ execAll fuel stmts
      ⦃⇓? r ctx s => ⌜Post K (symAll K fuel stmts) g r ctx s⌝⦄)
    (inner : Array Statement) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec (fuel + 1) (.traceable inner)
      ⦃⇓? r ctx s => ⌜Post K (symExec K (fuel + 1) (.traceable inner)) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [exec, hAll]
  all_goals rename_i ha
  all_goals refine ⟨ha.1, ha.2.1, fun hok r' ws hsym => ?_⟩
  all_goals simp only [symExec] at hsym
  all_goals cases hs : symAll K fuel inner with
    | none => simp [hs] at hsym
    | some q =>
      obtain ⟨ro, ws2⟩ := q
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at hsym
      obtain ⟨rfl, hc, hout⟩ := ha.2.2 hok ro ws2 hs
      simp at hsym; obtain ⟨rfl, rfl⟩ := hsym; exact ⟨rfl, hc, hout⟩

theorem exec_static (K : Know) (fuel : Nat) (t : StaticStatementType) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec (fuel + 1) (.static t)
      ⦃⇓? r ctx s => ⌜Post K (symExec K (fuel + 1) (.static t)) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  cases t <;> mvcgen [exec, staticStatement, startWritingIntermediate] <;>
    simp_all +zetaDelta [Post, Matches, symExec, Clean, applyWs]

theorem eval_union2 (cctx : CommunityContext) (cs : Array Community) :
    CommunitySetExpr.eval cctx policyFuel (.union #[.input, .literal cs]) =
      .ok (CommunitySet.ofArray (cctx.input.toArray ++ (CommunitySet.ofArray cs).toArray)) := by
  rw [show policyFuel = 254 + 1 + 1 from rfl]
  rw [CommunitySetExpr.eval]
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil]
  rw [CommunitySetExpr.eval, CommunitySetExpr.eval]
  simp [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem unionLit_eq {e : CommunitySetExpr} {cs : Array Community} (h : unionLit? e = some cs) :
    e = .union #[.input, .literal cs] := by
  cases e with
  | union es =>
    simp only [unionLit?] at h
    split at h
    · rename_i hl
      simp at h; subst h
      congr
      exact Array.toList_inj.mp (by simpa using hl)
    · cases h
  | _ => simp [unionLit?] at h

theorem exec_lp (K : Know) (fuel : Nat) (v : Int) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec (fuel + 1) (.setLocalPreference (.literal v))
      ⦃⇓? r ctx s => ⌜Post K (symExec K (fuel + 1) (.setLocalPreference (.literal v))) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [exec, evalLong, writeBgp, write]
  case vc1.isTrue =>
    rename_i h _ _
    obtain ⟨hR, horig, hc⟩ := h
    refine ⟨hR, horig, fun hok r' ws hs => ?_⟩
    simp [symExec] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨hcl, hout⟩ := hc hok
    simp_all +zetaDelta [Clean, applyWs, applyW]
  case vc2.isFalse =>
    rename_i h hb
    simp [h.1.kind, OutputKind.hasBgpAttributes] at hb


theorem exec_metric (K : Know) (fuel : Nat) (v : Int) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec (fuel + 1) (.setMetric (.literal v))
      ⦃⇓? r ctx s => ⌜Post K (symExec K (fuel + 1) (.setMetric (.literal v))) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [exec, evalLong, writeBgp, write]
  rename_i h _
  obtain ⟨hR, horig, hc⟩ := h
  refine ⟨hR, horig, fun hok r' ws hs => ?_⟩
  simp [symExec] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨hcl, hout⟩ := hc hok
  simp_all +zetaDelta [Clean, applyWs, applyW]

theorem liftEval_ok {α : Type} (v : α) : liftEval (.ok v : EvalM α) = pure v := rfl

theorem exec_comm (K : Know) (fuel : Nat) (e : CommunitySetExpr) (cs : Array Community)
    (he : unionLit? e = some cs) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec (fuel + 1) (.setCommunities e)
      ⦃⇓? r ctx s => ⌜Post K (symExec K (fuel + 1) (.setCommunities e)) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  have he' := unionLit_eq he
  subst he'
  simp only [exec, eval_union2, liftEval_ok]
  mvcgen [writeBgp, write, communityContext, readCommunities, intermediate]
  all_goals (have hpre := ‹Runs K _ ∧ _ = _ ∧ _›; obtain ⟨hR, horig, hc⟩ := hpre; subst horig)
  all_goals simp_all +zetaDelta [Post, hR.useOut, hR.kind, Matches, symExec, unionLit?, Clean, applyWs, applyW, OutputKind.hasBgpAttributes]

theorem cse_input (cctx : CommunityContext) : CommunitySetExpr.eval cctx policyFuel .input = .ok cctx.input := rfl

theorem eval_comm (K : Know) (fuel : Nat) (me : CommunitySetMatchExpr) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ eval (fuel + 1) (.matchCommunities .input me)
      ⦃⇓? r ctx s => ⌜Post K (symEval K (fuel + 1) (.matchCommunities .input me)) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  simp only [eval, cse_input, liftEval_ok]
  mvcgen [communityContext, readCommunities, intermediate, liftEval]
  all_goals (have hpre := ‹Runs K _ ∧ _ = _ ∧ _›; obtain ⟨hR, horig, hc⟩ := hpre; subst horig)
  all_goals (generalize hx : CommunitySetMatchExpr.eval _ _ _ _ = x; cases x)
  all_goals (try (show (wp⟦(throw _ : Except String _)⟧ _).down; simp; exact True.intro))
  all_goals (show (wp⟦(pure _ : Except String _)⟧ _).down; simp only [WP.pure])
  all_goals refine ⟨hR, rfl, fun hok r' ws hs => ?_⟩
  all_goals obtain ⟨hcl, hout⟩ := hc hok
  all_goals simp only [symEval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
  all_goals obtain ⟨v, hv, rfl, rfl⟩ := hs
  case vc1.isTrue.ok => exfalso; rename_i hu _ _; simp [hR.useOut] at hu
  case vc2.isFalse.isTrue.h_1.ok => exfalso; rename_i hr _ _ _ _; simp [Clean, hr] at hcl
  case vc4.isFalse.isFalse.ok =>
    rw [symCsme_sound K _ hR.config _ hR.comms _ _ _ hv] at hx; cases hx
    exact ⟨rfl, hcl, by simp [applyWs, hout]⟩

theorem eval_pfx (K : Know) (fuel : Nat) (n : String) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ eval (fuel + 1) (.matchPrefixSet (.named n))
      ⦃⇓? r ctx s => ⌜Post K (symEval K (fuel + 1) (.matchPrefixSet (.named n))) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [eval]
  case vc1.h_1 =>
    rename_i h _ l hl
    obtain ⟨hR, horig, hc⟩ := h
    subst horig
    refine ⟨hR, rfl, fun hok r' ws hs => ?_⟩
    obtain ⟨hcl, hout⟩ := hc hok
    simp [symEval] at hs
    obtain ⟨hn', rfl, rfl⟩ := hs
    rw [hR.config] at hl
    have := hR.pfx n hn' l hl
    simp +zetaDelta [this, hcl, applyWs, hout]
  case vc2.h_2 =>
    rename_i h _ hl _
    obtain ⟨hR, horig, hc⟩ := h
    subst horig
    refine ⟨hR, rfl, fun hok r' ws hs => ?_⟩
    obtain ⟨hcl, hout⟩ := hc hok
    simp [symEval] at hs
    obtain ⟨hn', rfl, rfl⟩ := hs
    simp +zetaDelta [Clean] at hcl ⊢; simp [hcl, applyWs, hout]

theorem eval_call (K : Know) (fuel : Nat)
    (hCall : ∀ p (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ callPolicy fuel p
      ⦃⇓? r ctx s => ⌜Post K (symCall K fuel p) g r ctx s⌝⦄)
    (name : String) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ eval (fuel + 1) (.call name)
      ⦃⇓? r ctx s => ⌜Post K (symEval K (fuel + 1) (.call name)) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [eval, hCall, lookupPolicy]
  case vc1.h_1 =>
    rename_i h hn _
    obtain ⟨hR, horig, hc⟩ := h
    refine ⟨hR, horig, fun hok r' ws hs => ?_⟩
    rw [hR.config] at hn
    simp [symEval, hn] at hs
  case vc4.h_2.post.success =>
    rename_i h p hp _ r _ _ hm _
    obtain ⟨hR, horig, hc⟩ := h
    refine ⟨hm.1, hm.2.1, fun hok r' ws hs => ?_⟩
    rw [hR.config] at hp
    simp only [symEval, hp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hs
    obtain ⟨⟨r0, ws0⟩, hs0, rfl, rfl⟩ := hs
    obtain ⟨rfl, hcl, hout⟩ := hm.2.2 hok r0 ws0 hs0
    obtain ⟨hcl0, _⟩ := hc hok
    simp only [Clean, Bool.and_eq_true, Bool.not_eq_true'] at hcl hcl0
    refine ⟨by cases r; rfl, ?_, hout⟩
    simp +zetaDelta [Clean, hcl, hcl0]

set_option maxHeartbeats 1000000 in
/-- **Soundness of the symbolic evaluator**, at every fuel. -/
theorem sym_sound (K : Know) : ∀ fuel,
    (∀ stmts (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ execAll fuel stmts
      ⦃⇓? r ctx s => ⌜Post K (symAll K fuel stmts) g r ctx s⌝⦄) ∧
    (∀ p (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ callPolicy fuel p
      ⦃⇓? r ctx s => ⌜Post K (symCall K fuel p) g r ctx s⌝⦄) ∧
    (∀ st (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec fuel st
      ⦃⇓? r ctx s => ⌜Post K (symExec K fuel st) g r ctx s⌝⦄) ∧
    (∀ e (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ eval fuel e
      ⦃⇓? r ctx s => ⌜Post K (symEval K fuel e) g r ctx s⌝⦄) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ g => ?_, fun _ g => ?_, fun _ g => ?_, fun _ g => ?_⟩ <;>
      exact unsupported K _ _ (by simp [symAll, symCall, symExec, symEval]) g id
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval⟩ := ih
    refine ⟨fun stmts g => all_sound K fuel hExec stmts g, fun p g => call_sound K fuel hExec p g,
      fun st g => ?_, fun e g => ?_⟩
    · cases st with
      | static t => exact exec_static K fuel t g
      | ifThen gd ts fs => exact exec_ifThen K fuel hAll hEval gd ts fs g
      | traceable inner => exact exec_traceable K fuel hAll inner g
      | setLocalPreference e =>
        cases e with
        | literal v => exact exec_lp K fuel v g
        | _ => exact unsupported K _ _ (by simp [symExec]) g id
      | setMetric e =>
        cases e with
        | literal v => exact exec_metric K fuel v g
        | _ => exact unsupported K _ _ (by simp [symExec]) g id
      | setCommunities e =>
        cases he : unionLit? e with
        | some cs => exact exec_comm K fuel e cs he g
        | none => exact unsupported K _ _ (by simp [symExec, he]) g id
      | _ => exact unsupported K _ _ (by simp [symExec]) g id
    · cases e with
      | call name => exact eval_call K fuel hCall name g
      | conjunction es => exact conj_sound K fuel hEval es g
      | matchCommunities se me =>
        cases se with
        | input => exact eval_comm K fuel me g
        | _ => exact unsupported K _ _ (by simp [symEval]) g id
      | matchPrefixSet ps =>
        cases ps with
        | named n => exact eval_pfx K fuel n g
        | _ => exact unsupported K _ _ (by simp [symEval]) g id
      | _ => exact unsupported K _ _ (by simp [symEval]) g id


/-- What `process` gives, by the symbolic evaluation of the policy. -/
theorem process_sym {K : Know} {ctx : Context} {policy : RoutingPolicy} {output : Route} {o : Outcome}
    (h : process ctx policy output = .ok o) (hR : Runs K ctx) {r : Result} {ws : List W}
    (hsym : symCall K policyFuel policy = some (r, ws)) :
    o.accepted = r.value ∧ o.output = applyWs ctx.original ws output := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    have := triple_result ((sym_sound K policyFuel).2.1 policy ⟨output, ctx.original, true⟩)
      (P := fun ctx' s => Pre K ⟨output, ctx.original, true⟩ ctx' s)
      ⟨hR, rfl, fun _ => ⟨rfl, rfl⟩⟩ hres
    obtain ⟨_, _, hm⟩ := this
    obtain ⟨rfl, hcl, hout⟩ := hm rfl r ws hsym
    simp only [Clean, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hcl
    exact ⟨by simp [hcl.2], hout⟩

end FatTreeProof
