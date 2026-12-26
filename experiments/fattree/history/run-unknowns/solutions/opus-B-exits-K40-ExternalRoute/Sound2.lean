import experiments.fattree.runs.trial.Sound

/-!
# `absExec` decides, then the interpreter does not fail

The same induction as `sound`, with only the flags of the state: whatever route the policy
writes, a run that `absExec` decides succeeds with the same result.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Policy

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The flags of a run in the fragment. -/
structure SInv2 (s : State) : Prop where
  rfi : s.readFromIntermediate = false
  sup : s.suppressed = none
  lda : s.localDefaultAction = false
  da : s.defaultAction = false

theorem sound2 (E : AEnv) (ctx : Context) (hc : CtxOk E ctx) : ∀ f : Nat,
    (∀ st A s r A', SInv2 s → absExec E f st A = some (r, A') →
      ∃ s', runP (exec f st) ctx s = .ok (r, s') ∧ SInv2 s') ∧
    (∀ sts A s r A', SInv2 s → absExecAll E f sts A = some (r, A') →
      ∃ s', runP (execAll f sts) ctx s = .ok (r, s') ∧ SInv2 s') ∧
    (∀ p A s r A', SInv2 s → absCall E f p A = some (r, A') →
      ∃ s', runP (callPolicy f p) ctx s = .ok (r, s') ∧ SInv2 s') ∧
    (∀ e A s r A', SInv2 s → absEval E f e A = some (r, A') →
      ∃ s', runP (eval f e) ctx s = .ok (r, s') ∧ SInv2 s') := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ _ _ _ h <;>
      simp [absExec, absExecAll, absCall, absEval] at h
  | succ f ih =>
    obtain ⟨ihS, ihA, ihC, ihE⟩ := ih
    have hfin : ∀ sts A s r A', SInv2 s → finishAll (absExecAll E f sts A) = some (r, A') →
        ∃ s', runP (do match ← execAll f sts with
          | some r => pure r
          | none => pure { fallThrough := true }) ctx s = .ok (r, s') ∧ SInv2 s' := by
      intro sts A s r A' hs h
      unfold finishAll at h
      split at h
      · rename_i r0 A0 heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s', h1, h2⟩ := ihA sts A s (some r0) A0 hs heq
        exact ⟨s', by rw [runP_bind h1]; rfl, h2⟩
      · rename_i A0 heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s', h1, h2⟩ := ihA sts A s none A0 hs heq
        exact ⟨s', by rw [runP_bind h1]; rfl, h2⟩
      · cases h
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- statements
      intro st A s r A' hs h
      cases st with
      | static t =>
        cases t <;> simp only [absExec, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> refine ⟨s, ?_, hs⟩ <;>
          simp only [exec, runP] <;> psimp <;> simp [hs.lda]
      | ifThen g ts fs =>
        simp only [absExec] at h
        split at h
        · rename_i gr A1 hg
          obtain ⟨s1, h1, hs1⟩ := ihE g A s gr A1 hs hg
          simp only [exec]
          rw [runP_bind h1]
          by_cases hx : gr.exit = true
          · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨s1, by simp [hx]; rfl, hs1⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact hfin _ A1 s1 r A' hs1 h
        · cases h
      | traceable inner =>
        simp only [absExec] at h
        simp only [exec]
        exact hfin _ A s r A' hs h
      | setCommunities e =>
        simp only [absExec] at h
        split at h
        · rename_i es
          split at h
          · rename_i L hes
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hes' : es = #[.input, .literal L] := by
              cases es; simp_all
            subst hes'
            refine ⟨?w5, ?h5, ?h6⟩
            case h5 =>
              simp only [exec, runP, communityContext, readCommunities]
              psimp [hc.kind, hc.use, hs.rfi, OutputKind.hasBgpAttributes]
              rw [eval_union]
            case h6 =>
              exact ⟨hs.rfi, hs.sup, hs.lda, hs.da⟩
          · cases h
        · cases h
      | setLocalPreference e =>
        cases e <;> simp only [absExec, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?w, ?h1, ?h2⟩
        case h1 => simp only [exec, runP]; psimp; simp only [hc.kind, OutputKind.hasBgpAttributes]; rfl
        case h2 =>
          exact ⟨hs.rfi, hs.sup, hs.lda, hs.da⟩
      | setMetric e =>
        cases e <;> simp only [absExec, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?w2, ?h3, ?h4⟩
        case h3 => simp only [exec, runP]; psimp; rfl
        case h4 => exact ⟨hs.rfi, hs.sup, hs.lda, hs.da⟩
      | comment =>
        simp only [absExec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨s, rfl, hs⟩
      | _ => simp [absExec] at h
    · -- execAll
      intro sts A s r A' hs h
      simp only [absExecAll] at h
      simp only [execAll]
      rw [← Array.forIn_toList]
      generalize sts.toList = L at h ⊢
      induction L generalizing A s with
      | nil =>
        simp only [seqStmts, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨s, rfl, hs⟩
      | cons st rest ihL =>
        simp only [seqStmts] at h
        split at h
        · rename_i r0 A0 h0
          obtain ⟨s0, hr0, hs0⟩ := ihS st A s r0 A0 hs h0
          simp only [List.forIn_cons, bind_assoc]
          rw [runP_bind hr0]
          by_cases hx : (r0.exit || r0.ret) = true
          · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨s0, by simp only [hx, ↓reduceIte, pure_bind]; rfl, hs0⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
            simp only [hx, Bool.false_eq_true, ↓reduceIte, pure_bind]
            exact ihL A0 s0 hs0 h
        · cases h
    · -- callPolicy
      intro p A s r A' hs h
      simp only [absCall] at h
      simp only [callPolicy]
      rw [← Array.forIn_toList]
      generalize p.statements.toList = L at h ⊢
      induction L generalizing A s with
      | nil =>
        simp only [callStmts, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨s, ?_, hs⟩
        simp only [List.forIn_nil, pure_bind]
        psimp
        simp [hs.da]
      | cons st rest ihL =>
        simp only [callStmts] at h
        split at h
        · rename_i r0 A0 h0
          obtain ⟨s0, hr0, hs0⟩ := ihS st A s r0 A0 hs h0
          simp only [List.forIn_cons, bind_assoc]
          rw [runP_bind hr0]
          by_cases hx : r0.exit = true
          · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨s0, by simp only [hx, ↓reduceIte, pure_bind]; rfl, hs0⟩
          · by_cases hy : r0.ret = true
            · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨s0, by simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl, hs0⟩
            · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h
              simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, pure_bind]
              exact ihL A0 s0 hs0 h
        · cases h
    · -- eval
      intro e A s r A' hs h
      cases e with
      | static t =>
        cases t <;> simp only [absEval, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
        all_goals obtain ⟨rfl, rfl⟩ := h; exact ⟨s, rfl, hs⟩
      | call name =>
        simp only [absEval] at h
        split at h
        · rename_i p hp
          split at h
          · rename_i r0 A0 h0
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hs1 : SInv2 { s with callExprContext := true } :=
              ⟨hs.rfi, hs.sup, hs.lda, hs.da⟩
            obtain ⟨s0, hr0, hs0⟩ := ihC p A _ r0 A0 hs1 h0
            refine ⟨{ s0 with callExprContext := s.callExprContext, localDefaultAction := s.localDefaultAction }, ?_, ?_⟩
            · simp only [eval, lookupPolicy, ← hc.cfg] at hp ⊢
              have hr0' := hr0
              simp only [runP] at hr0'
              psimp at hr0'
              psimp [hp, hr0']
            · exact ⟨hs0.rfi, hs0.sup, by simp [hs.lda], hs0.da⟩
          · cases h
        · cases h
      | conjunction es =>
        simp only [absEval] at h
        simp only [eval]
        rw [← Array.forIn_toList]
        generalize es.toList = L at h ⊢
        induction L generalizing A s with
        | nil =>
          simp only [conjLoop, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨s, rfl, hs⟩
        | cons c rest ihL =>
          simp only [conjLoop] at h
          split at h
          · rename_i r0 A0 h0
            obtain ⟨s0, hr0, hs0⟩ := ihE c A s r0 A0 hs h0
            simp only [List.forIn_cons, bind_assoc]
            rw [runP_bind hr0]
            by_cases hx : r0.exit = true
            · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨s0, by simp only [hx, ↓reduceIte, pure_bind]; rfl, hs0⟩
            · by_cases hy : r0.value = false
              · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨s0, by simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  pure_bind]; rfl, hs0⟩
              · simp only [Bool.not_eq_false] at hy
                simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at h
                simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_true, pure_bind]
                exact ihL A0 s0 hs0 h
          · cases h
      | not e =>
        simp only [absEval] at h
        split at h
        · rename_i r0 A0 h0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s0, hr0, hs0⟩ := ihE e A s r0 A0 hs h0
          refine ⟨s0, ?_, hs0⟩
          simp only [eval]
          rw [runP_bind hr0]
          rfl
        · cases h
      | matchPrefixSet ps =>
        simp only [absEval] at h
        split at h
        · rename_i b hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨s, ?_, hs⟩
          cases ps with
          | explicit sp =>
            simp only [eval]; psimp [hc.pfxExplicit sp b hb]
          | named name =>
            obtain ⟨l, hl, hp⟩ := hc.pfxNamed name b hb
            simp only [eval]; psimp [hl, hp]
        · cases h
      | matchCommunities se me =>
        simp only [absEval] at h
        cases se <;> simp only [reduceCtorEq] at h
        split at h
        · rename_i b hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨s, ?_, hs⟩
          have hin : CommunitySetExpr.eval ⟨ctx.config, ctx.original.communities⟩ policyFuel .input =
              .ok ctx.original.communities := by
            show CommunitySetExpr.eval _ (255 + 1) _ = _
            unfold CommunitySetExpr.eval; rfl
          have hm := absCSM_sound E ctx.original.communities hc.kn policyFuel me b hb
          rw [← hc.cfg] at hm
          simp only [eval, communityContext, readCommunities]
          psimp [hc.use, hs.rfi, hin, hm]
        · cases h
      | _ => simp [absEval] at h

end FatTree.Exits.K40.Sol
